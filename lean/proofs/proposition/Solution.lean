import Target

private lemma be5c_neutral_dot_zero {m : ℕ} {σ : Fin m → Fin m} {κ : Fin m → ℝ} {r : ℝ}
    (hσ : Function.Involutive σ) (hr : 0 < r) (hκ : ∀ z, 0 < κ z)
    {p x : Fin m → ℝ}
    (hp : ∀ z, r * p (σ z) = κ z * p z)
    (hx : ∀ z, κ z * x (σ z) = -r * x z) :
    Finset.univ.sum (fun z => p z * x z) = 0 := by
  have hsum_eq :
      Finset.univ.sum (fun z => p (σ z) * x (σ z)) =
        Finset.univ.sum (fun z => p z * x z) :=
    Fintype.sum_equiv hσ.toPerm _ _ (fun _ => rfl)
  have hterm : ∀ z : Fin m, p (σ z) * x (σ z) = -(p z * x z) := by
    intro z
    have hrκ : r * κ z ≠ 0 := mul_ne_zero (ne_of_gt hr) (ne_of_gt (hκ z))
    apply mul_left_cancel₀ hrκ
    have h1 := hp z
    have h2 := hx z
    calc
      r * κ z * (p (σ z) * x (σ z)) = (r * p (σ z)) * (κ z * x (σ z)) := by ring
      _ = (κ z * p z) * (-r * x z) := by rw [h1, h2]
      _ = r * κ z * -(p z * x z) := by ring
  have hneg :
      Finset.univ.sum (fun z => p (σ z) * x (σ z)) =
        -Finset.univ.sum (fun z => p z * x z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun z _ => hterm z)
  linarith

private lemma be5c_prob_single {m : ℕ} (z : Fin m) :
    (∀ j : Fin m, 0 ≤ (Pi.single z (1 : ℝ) : Fin m → ℝ) j) ∧
      Finset.univ.sum (fun j : Fin m => (Pi.single z (1 : ℝ) : Fin m → ℝ) j) = 1 := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = z
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp

private lemma be5c_dot_single {m : ℕ} (z : Fin m) (x : Fin m → ℝ) :
    Finset.univ.sum (fun j : Fin m => (Pi.single z (1 : ℝ) : Fin m → ℝ) j * x j) = x z := by
  rw [Finset.sum_eq_single z]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hz
    exact absurd (Finset.mem_univ z) hz

private lemma be5c_dot_pos_of_prob {m : ℕ} {p x : Fin m → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : Finset.univ.sum p = 1) (hx : ∀ z, 0 < x z) :
    0 < Finset.univ.sum (fun z => p z * x z) := by
  have hex : ∃ z : Fin m, 0 < p z := by
    by_contra h
    push Not at h
    have hzero : ∀ z : Fin m, p z = 0 := fun z => le_antisymm (h z) (hp0 z)
    have : Finset.univ.sum p = 0 := Finset.sum_eq_zero (fun z _ => hzero z)
    linarith
  rcases hex with ⟨z₀, hz₀⟩
  exact Finset.sum_pos' (fun z _ => mul_nonneg (hp0 z) (le_of_lt (hx z)))
    ⟨z₀, Finset.mem_univ z₀, mul_pos hz₀ (hx z₀)⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro m N σ κ K A B f hm hσ hκ hK hA_indep hB hf_indep hf_diff
  dsimp only
  intro hs_pos pStar hpStar_prob hpStar_pos hpStar_neut γ hγ
  let u : Fin m → ℝ → ℝ := fun z t => Finset.univ.sum (fun ν => f ν t * A ν z)
  let s : Fin m → ℝ → ℝ := fun z t => Finset.univ.sum (fun ν => f ν t * (A ν z + B ν z))
  let invariant : ℝ := 1 / (1 + Real.sqrt K)
  let w : Fin m → ℝ → ℝ := fun z t => u z t - invariant * s z t
  let dot : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun p x => Finset.univ.sum (fun z => p z * x z)
  let probability : (Fin m → ℝ) → Prop := fun p => (∀ z, 0 ≤ p z) ∧ Finset.univ.sum p = 1
  let neutral : (Fin m → ℝ) → Prop := fun p => ∀ z, Real.sqrt K * p (σ z) = κ z * p z
  let wRate : Fin m → ℝ := fun z => deriv (w z) γ
  let sRate : Fin m → ℝ := fun z => deriv (s z) γ
  have hdot_single : ∀ (z : Fin m) (x : Fin m → ℝ), dot (Pi.single z 1) x = x z :=
    be5c_dot_single
  have hz0_fin : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hK_pos : 0 < K := by
    have := hK ⟨0, hm⟩
    rw [← this]
    exact mul_pos (hκ ⟨0, hm⟩) (hκ (σ ⟨0, hm⟩))
  have hr_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hr_sq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (le_of_lt hK_pos)
  have h1r_pos : 0 < 1 + Real.sqrt K := by linarith
  have h1r_ne : 1 + Real.sqrt K ≠ 0 := ne_of_gt h1r_pos
  have hs_eq : ∀ z t, s z t = u z t + κ z * u (σ z) t := by
    intro z t
    dsimp only [s, u]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ν _ => ?_)
    rw [hB ν z]
    ring
  have hw_pair : ∀ z t, κ z * w (σ z) t = -Real.sqrt K * w z t := by
    intro z t
    have hs1 := hs_eq z t
    have hs2 := hs_eq (σ z) t
    rw [hσ z] at hs2
    have hKz := hK z
    dsimp only [w, invariant]
    rw [hs1, hs2]
    have hκsq : κ z * κ (σ z) = Real.sqrt K * Real.sqrt K := by rw [hKz, hr_sq]
    field_simp [h1r_ne]
    linear_combination -u z t * hκsq
  have hwRate_pair : ∀ z, κ z * wRate (σ z) = -Real.sqrt K * wRate z := by
    intro z
    have hκne : κ z ≠ 0 := ne_of_gt (hκ z)
    have hfn : w (σ z) = fun t => (-(Real.sqrt K / κ z)) * w z t := by
      funext t
      have hp := hw_pair z t
      apply mul_left_cancel₀ hκne
      calc
        κ z * w (σ z) t = -Real.sqrt K * w z t := hp
        _ = κ z * (-(Real.sqrt K / κ z) * w z t) := by field_simp [hκne]
    have hd : wRate (σ z) = (-(Real.sqrt K / κ z)) * wRate z := by
      dsimp only [wRate]
      rw [hfn, deriv_const_mul_field]
    rw [hd]
    field_simp [hκne]
  have hneut_w : ∀ p, neutral p → dot p (fun z => w z γ) = 0 := fun p hp =>
    be5c_neutral_dot_zero hσ hr_pos hκ hp (fun z => hw_pair z γ)
  have hneut_wRate : ∀ p, neutral p → dot p wRate = 0 := fun p hp =>
    be5c_neutral_dot_zero hσ hr_pos hκ hp hwRate_pair
  have hf_diffAt : ∀ ν, DifferentiableAt ℝ (f ν) γ := fun ν =>
    (hf_diff ν).differentiableAt (isOpen_Ioo.mem_nhds hγ)
  have hu_diffAt : ∀ z, DifferentiableAt ℝ (u z) γ := fun z =>
    DifferentiableAt.fun_sum (fun ν _ => (hf_diffAt ν).mul_const (A ν z))
  have hs_diffAt : ∀ z, DifferentiableAt ℝ (s z) γ := fun z =>
    DifferentiableAt.fun_sum (fun ν _ => (hf_diffAt ν).mul_const (A ν z + B ν z))
  have hw_diffAt : ∀ z, DifferentiableAt ℝ (w z) γ := fun z =>
    (hu_diffAt z).sub ((hs_diffAt z).const_mul invariant)
  have hD_pos : 0 < dot pStar (fun j => s j γ) :=
    be5c_dot_pos_of_prob hpStar_prob.1 hpStar_prob.2 (fun z => hs_pos z γ hγ)
  have hgeom_eq : ∀ p : Fin m → ℝ,
      dot (fun z => p z - pStar z) (fun z => w z γ / dot pStar (fun j => s j γ)) =
        dot p (fun z => w z γ) / dot pStar (fun j => s j γ) := by
    intro p
    have hpw : dot pStar (fun z => w z γ) = 0 := hneut_w pStar hpStar_neut
    dsimp only [dot] at hpw ⊢
    calc
      Finset.univ.sum (fun z => (p z - pStar z) * (w z γ / Finset.univ.sum (fun j => pStar j * s j γ)))
          = Finset.univ.sum (fun z => (p z * w z γ - pStar z * w z γ) /
              Finset.univ.sum (fun j => pStar j * s j γ)) := by
            refine Finset.sum_congr rfl (fun z _ => ?_); ring
      _ = (Finset.univ.sum (fun z => p z * w z γ) - Finset.univ.sum (fun z => pStar z * w z γ)) /
            Finset.univ.sum (fun j => pStar j * s j γ) := by
            rw [← Finset.sum_div, Finset.sum_sub_distrib]
      _ = Finset.univ.sum (fun z => p z * w z γ) /
            Finset.univ.sum (fun j => pStar j * s j γ) := by
            rw [hpw, sub_zero]
  have hanal_eq : ∀ p : Fin m → ℝ, probability p →
      deriv (fun t => dot p (fun z => u z t) / dot p (fun z => s z t)) γ =
        (dot p wRate * dot p (fun z => s z γ) - dot p (fun z => w z γ) * dot p sRate) /
          (dot p (fun z => s z γ)) ^ 2 := by
    intro p hp
    have hSγ_pos : 0 < dot p (fun z => s z γ) :=
      be5c_dot_pos_of_prob hp.1 hp.2 (fun z => hs_pos z γ hγ)
    have hSγ_ne : dot p (fun z => s z γ) ≠ 0 := ne_of_gt hSγ_pos
    have hW_deriv : HasDerivAt (fun t => dot p (fun z => w z t)) (dot p wRate) γ :=
      HasDerivAt.fun_sum (fun z _ => (hw_diffAt z).hasDerivAt.const_mul (p z))
    have hS_deriv : HasDerivAt (fun t => dot p (fun z => s z t)) (dot p sRate) γ :=
      HasDerivAt.fun_sum (fun z _ => (hs_diffAt z).hasDerivAt.const_mul (p z))
    have hdiv_deriv : HasDerivAt
        (fun t => invariant + dot p (fun z => w z t) / dot p (fun z => s z t))
        ((dot p wRate * dot p (fun z => s z γ) - dot p (fun z => w z γ) * dot p sRate) /
          (dot p (fun z => s z γ)) ^ 2) γ :=
      (hW_deriv.div hS_deriv hSγ_ne).const_add invariant
    have hev : (fun t => dot p (fun z => u z t) / dot p (fun z => s z t)) =ᶠ[nhds γ]
        (fun t => invariant + dot p (fun z => w z t) / dot p (fun z => s z t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hγ] with t ht
      have hSt_ne : dot p (fun z => s z t) ≠ 0 :=
        ne_of_gt (be5c_dot_pos_of_prob hp.1 hp.2 (fun z => hs_pos z t ht))
      have hU_eq : dot p (fun z => u z t) =
          invariant * dot p (fun z => s z t) + dot p (fun z => w z t) := by
        dsimp only [dot, w]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun z _ => ?_); ring
      rw [hU_eq, add_div, mul_div_cancel_right₀ invariant hSt_ne]
    exact (hdiv_deriv.congr_of_eventuallyEq hev).deriv
  change
    (∀ (p : Fin m → ℝ), probability p → ¬ neutral p →
      (0 < dot (fun z => p z - pStar z) (fun z => w z γ / dot pStar (fun j => s j γ)) ↔
        0 < deriv (fun t => dot p (fun z => u z t) / dot p (fun z => s z t)) γ) ∧
      (dot (fun z => p z - pStar z) (fun z => w z γ / dot pStar (fun j => s j γ)) < 0 ↔
        deriv (fun t => dot p (fun z => u z t) / dot p (fun z => s z t)) γ < 0)) ↔
    (((∀ z, w z γ = 0) ∧ (∀ z, wRate z = 0)) ∨
      ((∃ z, w z γ ≠ 0) ∧
        ∃ scale : ℝ,
          (∀ z, wRate z = scale * w z γ) ∧
          (∀ z, 0 ≤ scale * s z γ - sRate z) ∧
          (∀ z, w z γ ≠ 0 → 0 < scale * s z γ - sRate z)))
  constructor
  · intro hlhs
    have hker : ∀ v : Fin m → ℝ, dot v (fun z => w z γ) = 0 → dot v wRate = 0 := by
      intro v hv
      let sv : ℝ := Finset.univ.sum v
      let v0 : Fin m → ℝ := fun z => v z - sv * pStar z
      have hv0_sum : Finset.univ.sum v0 = 0 := by
        dsimp only [v0, sv]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hpStar_prob.2, mul_one, sub_self]
      have hv0_w : dot v0 (fun z => w z γ) = 0 := by
        have h1 : dot v0 (fun z => w z γ) =
            dot v (fun z => w z γ) - sv * dot pStar (fun z => w z γ) := by
          dsimp only [dot, v0]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun z _ => ?_); ring
        rw [h1, hv, hneut_w pStar hpStar_neut, mul_zero, sub_zero]
      have hv0_wRate : dot v0 wRate = dot v wRate := by
        have h1 : dot v0 wRate = dot v wRate - sv * dot pStar wRate := by
          dsimp only [dot, v0]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun z _ => ?_); ring
        rw [h1, hneut_wRate pStar hpStar_neut, mul_zero, sub_zero]
      rw [← hv0_wRate]
      by_cases hvn : neutral v0
      · exact hneut_wRate v0 hvn
      · let M : ℝ := 1 + Finset.univ.sum (fun z => |v0 z|)
        have hM_pos : 0 < M := by
          have : 0 ≤ Finset.univ.sum (fun z => |v0 z|) :=
            Finset.sum_nonneg (fun z _ => abs_nonneg _)
          linarith
        let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty pStar
        have hδ_pos : 0 < δ := by
          rw [Finset.lt_inf'_iff]
          exact fun z _ => hpStar_pos z
        let ε : ℝ := δ / M
        have hε_pos : 0 < ε := div_pos hδ_pos hM_pos
        let p : Fin m → ℝ := fun z => pStar z + ε * v0 z
        have hp_prob : probability p := by
          refine ⟨fun z => ?_, ?_⟩
          · have hδ_le : δ ≤ pStar z := Finset.inf'_le pStar (Finset.mem_univ z)
            have habs_le : |v0 z| ≤ M := by
              have h1 : |v0 z| ≤ Finset.univ.sum (fun j => |v0 j|) :=
                Finset.single_le_sum (fun j _ => abs_nonneg (v0 j)) (Finset.mem_univ z)
              linarith
            have hbound : ε * |v0 z| ≤ δ := by
              dsimp only [ε]
              rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
              nlinarith
            have hneg_le : -(ε * |v0 z|) ≤ ε * v0 z := by
              have := neg_abs_le (v0 z)
              nlinarith
            dsimp only [p]
            linarith
          · dsimp only [p]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpStar_prob.2, hv0_sum, mul_zero, add_zero]
        have hp_nneut : ¬ neutral p := by
          intro hpn
          apply hvn
          intro z
          have h1 := hpn z
          have h2 := hpStar_neut z
          dsimp only [p] at h1
          have h3 : ε * (Real.sqrt K * v0 (σ z)) = ε * (κ z * v0 z) := by linarith
          exact mul_left_cancel₀ (ne_of_gt hε_pos) h3
        have hp_w : dot p (fun z => w z γ) = 0 := by
          have h1 : dot p (fun z => w z γ) =
              dot pStar (fun z => w z γ) + ε * dot v0 (fun z => w z γ) := by
            dsimp only [dot, p]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun z _ => ?_); ring
          rw [h1, hneut_w pStar hpStar_neut, hv0_w, mul_zero, add_zero]
        have hspec := hlhs p hp_prob hp_nneut
        rw [hgeom_eq p, hp_w, zero_div, hanal_eq p hp_prob, hp_w, zero_mul, sub_zero] at hspec
        have hSγ_pos : 0 < dot p (fun z => s z γ) :=
          be5c_dot_pos_of_prob hp_prob.1 hp_prob.2 (fun z => hs_pos z γ hγ)
        have hanal0 : dot p wRate * dot p (fun z => s z γ) / (dot p (fun z => s z γ)) ^ 2 = 0 := by
          have hnotpos : ¬ (0 < dot p wRate * dot p (fun z => s z γ) / (dot p (fun z => s z γ)) ^ 2) :=
            fun h => lt_irrefl 0 (hspec.1.mpr h)
          have hnotneg : ¬ (dot p wRate * dot p (fun z => s z γ) / (dot p (fun z => s z γ)) ^ 2 < 0) :=
            fun h => lt_irrefl 0 (hspec.2.mpr h)
          linarith
        have hpwRate : dot p wRate = 0 := by
          have hsq_ne : (dot p (fun z => s z γ)) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hSγ_pos)
          have hmul0 : dot p wRate * dot p (fun z => s z γ) = 0 :=
            (div_eq_zero_iff.mp hanal0).resolve_right hsq_ne
          exact (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hSγ_pos)
        have h2 : dot p wRate = dot pStar wRate + ε * dot v0 wRate := by
          dsimp only [dot, p]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun z _ => ?_); ring
        rw [h2, hneut_wRate pStar hpStar_neut, zero_add] at hpwRate
        exact (mul_eq_zero.mp hpwRate).resolve_left (ne_of_gt hε_pos)
    by_cases hw : ∀ z, w z γ = 0
    · left
      refine ⟨hw, fun z => ?_⟩
      have h1 : dot (Pi.single z 1) (fun j => w j γ) = 0 := by
        rw [hdot_single, hw z]
      have h2 := hker (Pi.single z 1) h1
      rwa [hdot_single] at h2
    · right
      push Not at hw
      rcases hw with ⟨z₀, hz₀⟩
      have hscale : ∀ z, wRate z = (wRate z₀ / w z₀ γ) * w z γ := by
        intro z
        let v : Fin m → ℝ := fun j =>
          w z γ * (Pi.single z₀ (1 : ℝ) : Fin m → ℝ) j -
            w z₀ γ * (Pi.single z (1 : ℝ) : Fin m → ℝ) j
        have hv_w : dot v (fun j => w j γ) = 0 := by
          have h1 : dot v (fun j => w j γ) =
              w z γ * dot (Pi.single z₀ 1) (fun j => w j γ) -
                w z₀ γ * dot (Pi.single z 1) (fun j => w j γ) := by
            dsimp only [dot, v]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun j _ => ?_); ring
          rw [h1, hdot_single, hdot_single]; ring
        have hv_wRate := hker v hv_w
        have h2 : dot v wRate = w z γ * wRate z₀ - w z₀ γ * wRate z := by
          have h1 : dot v wRate =
              w z γ * dot (Pi.single z₀ 1) wRate -
                w z₀ γ * dot (Pi.single z 1) wRate := by
            dsimp only [dot, v]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun j _ => ?_); ring
          rw [h1, hdot_single, hdot_single]
        rw [h2] at hv_wRate
        apply mul_left_cancel₀ hz₀
        calc
          w z₀ γ * wRate z = w z γ * wRate z₀ := by linarith
          _ = w z₀ γ * (wRate z₀ / w z₀ γ * w z γ) := by field_simp [hz₀]
      let c : Fin m → ℝ := fun z => (wRate z₀ / w z₀ γ) * s z γ - sRate z
      have hdotc_pos : ∀ p, probability p → dot p (fun z => w z γ) ≠ 0 → 0 < dot p c := by
        intro p hp hpw
        have hpn : ¬ neutral p := fun hn => hpw (hneut_w p hn)
        have hspec := hlhs p hp hpn
        rw [hgeom_eq p, hanal_eq p hp] at hspec
        have hnum : dot p wRate * dot p (fun z => s z γ) - dot p (fun z => w z γ) * dot p sRate =
            dot p (fun z => w z γ) * dot p c := by
          have hwR : dot p wRate = (wRate z₀ / w z₀ γ) * dot p (fun z => w z γ) := by
            dsimp only [dot]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun z _ => ?_)
            rw [hscale z]; ring
          have hc_eq : dot p c = (wRate z₀ / w z₀ γ) * dot p (fun z => s z γ) - dot p sRate := by
            dsimp only [dot, c]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun z _ => ?_); ring
          rw [hwR, hc_eq]; ring
        rw [hnum] at hspec
        have hSγ_sq : 0 < (dot p (fun z => s z γ)) ^ 2 :=
          pow_pos (be5c_dot_pos_of_prob hp.1 hp.2 (fun z => hs_pos z γ hγ)) 2
        rcases lt_or_gt_of_ne hpw with hneg | hpos
        · have h1 : dot p (fun z => w z γ) * dot p c / (dot p (fun z => s z γ)) ^ 2 < 0 :=
            hspec.2.mp (div_neg_of_neg_of_pos hneg hD_pos)
          have h2 : dot p (fun z => w z γ) * dot p c < 0 :=
            (div_neg_iff.mp h1).resolve_left (fun h => not_lt.mpr (le_of_lt hSγ_sq) h.2) |>.1
          nlinarith
        · have h1 : 0 < dot p (fun z => w z γ) * dot p c / (dot p (fun z => s z γ)) ^ 2 :=
            hspec.1.mp (div_pos hpos hD_pos)
          have h2 : 0 < dot p (fun z => w z γ) * dot p c :=
            (div_pos_iff.mp h1).resolve_right (fun h => not_lt.mpr (le_of_lt hSγ_sq) h.2) |>.1
          nlinarith
      have hcz_pos : ∀ z, w z γ ≠ 0 → 0 < c z := by
        intro z hzw
        have h1 := hdotc_pos (Pi.single z 1) (be5c_prob_single z) (by rw [hdot_single]; exact hzw)
        rwa [hdot_single] at h1
      have hcz0 : 0 < c z₀ := hcz_pos z₀ hz₀
      refine ⟨⟨z₀, hz₀⟩, wRate z₀ / w z₀ γ, hscale, ?_, hcz_pos⟩
      intro z
      by_cases hzw : w z γ = 0
      · by_contra hlt
        push Not at hlt
        let ε : ℝ := (-c z) / (2 * (c z₀ - c z))
        have hden : 0 < 2 * (c z₀ - c z) := by linarith
        have hε_pos : 0 < ε := div_pos (by linarith) hden
        have hε_lt1 : ε < 1 := by
          dsimp only [ε]
          rw [div_lt_one hden]
          linarith
        let p : Fin m → ℝ := fun j =>
          (1 - ε) * (Pi.single z (1 : ℝ) : Fin m → ℝ) j +
            ε * (Pi.single z₀ (1 : ℝ) : Fin m → ℝ) j
        have hp_prob : probability p := by
          have hsz := be5c_prob_single z
          have hsz0 := be5c_prob_single z₀
          refine ⟨fun j => add_nonneg (mul_nonneg (by linarith) (hsz.1 j))
            (mul_nonneg (le_of_lt hε_pos) (hsz0.1 j)), ?_⟩
          dsimp only [p]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsz.2, hsz0.2]
          ring
        have hpw : dot p (fun j => w j γ) = ε * w z₀ γ := by
          have h1 : dot p (fun j => w j γ) =
              (1 - ε) * dot (Pi.single z 1) (fun j => w j γ) +
                ε * dot (Pi.single z₀ 1) (fun j => w j γ) := by
            dsimp only [dot, p]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => ?_); ring
          rw [h1, hdot_single, hdot_single, hzw, mul_zero, zero_add]
        have hpc : dot p c = (1 - ε) * c z + ε * c z₀ := by
          have h1 : dot p c =
              (1 - ε) * dot (Pi.single z 1) c + ε * dot (Pi.single z₀ 1) c := by
            dsimp only [dot, p]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => ?_); ring
          rw [h1, hdot_single, hdot_single]
        have hpc_pos : 0 < dot p c :=
          hdotc_pos p hp_prob (by rw [hpw]; exact mul_ne_zero (ne_of_gt hε_pos) hz₀)
        rw [hpc] at hpc_pos
        have hpc_val : (1 - ε) * c z + ε * c z₀ = c z / 2 := by
          dsimp only [ε]
          have hne : c z₀ - c z ≠ 0 := by linarith
          field_simp [hne]
          ring
        linarith
      · exact le_of_lt (hcz_pos z hzw)
  · intro hrhs p hp hpn
    rw [hgeom_eq p, hanal_eq p hp]
    rcases hrhs with ⟨hw0, hwR0⟩ | ⟨_, scale, hscale, hc_nonneg, hc_pos⟩
    · have h1 : dot p (fun z => w z γ) = 0 :=
        Finset.sum_eq_zero (fun z _ => by dsimp only; rw [hw0 z, mul_zero])
      have h2 : dot p wRate = 0 :=
        Finset.sum_eq_zero (fun z _ => by rw [hwR0 z, mul_zero])
      rw [h1, h2]
      simp
    · let c : Fin m → ℝ := fun z => scale * s z γ - sRate z
      have hnum : dot p wRate * dot p (fun z => s z γ) - dot p (fun z => w z γ) * dot p sRate =
          dot p (fun z => w z γ) * dot p c := by
        have hwR : dot p wRate = scale * dot p (fun z => w z γ) := by
          dsimp only [dot]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          rw [hscale z]; ring
        have hc_eq : dot p c = scale * dot p (fun z => s z γ) - dot p sRate := by
          dsimp only [dot, c]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun z _ => ?_); ring
        rw [hwR, hc_eq]; ring
      rw [hnum]
      have hSγ_sq : 0 < (dot p (fun z => s z γ)) ^ 2 :=
        pow_pos (be5c_dot_pos_of_prob hp.1 hp.2 (fun z => hs_pos z γ hγ)) 2
      have hc_of_ne : dot p (fun z => w z γ) ≠ 0 → 0 < dot p c := by
        intro hne
        have hex : ∃ z : Fin m, p z * w z γ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne (Finset.sum_eq_zero (fun z _ => hall z))
        rcases hex with ⟨z, hz⟩
        have hpz : 0 < p z := lt_of_le_of_ne (hp.1 z) (Ne.symm (left_ne_zero_of_mul hz))
        have hwz : w z γ ≠ 0 := right_ne_zero_of_mul hz
        exact Finset.sum_pos' (fun j _ => mul_nonneg (hp.1 j) (hc_nonneg j))
          ⟨z, Finset.mem_univ z, mul_pos hpz (hc_pos z hwz)⟩
      constructor
      · constructor
        · intro hpos
          have hpw : 0 < dot p (fun z => w z γ) :=
            (div_pos_iff.mp hpos).resolve_right (fun h => not_lt.mpr (le_of_lt hD_pos) h.2) |>.1
          exact div_pos (mul_pos hpw (hc_of_ne (ne_of_gt hpw))) hSγ_sq
        · intro hpos
          have hmul : 0 < dot p (fun z => w z γ) * dot p c :=
            (div_pos_iff.mp hpos).resolve_right (fun h => not_lt.mpr (le_of_lt hSγ_sq) h.2) |>.1
          have hpw_ne : dot p (fun z => w z γ) ≠ 0 := left_ne_zero_of_mul (ne_of_gt hmul)
          have hpc : 0 < dot p c := hc_of_ne hpw_ne
          have hpw : 0 < dot p (fun z => w z γ) := by nlinarith
          exact div_pos hpw hD_pos
      · constructor
        · intro hneg
          have hpw : dot p (fun z => w z γ) < 0 :=
            (div_neg_iff.mp hneg).resolve_left (fun h => not_lt.mpr (le_of_lt hD_pos) h.2) |>.1
          exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hpw (hc_of_ne (ne_of_lt hpw))) hSγ_sq
        · intro hneg
          have hmul : dot p (fun z => w z γ) * dot p c < 0 :=
            (div_neg_iff.mp hneg).resolve_left (fun h => not_lt.mpr (le_of_lt hSγ_sq) h.2) |>.1
          have hpw_ne : dot p (fun z => w z γ) ≠ 0 := left_ne_zero_of_mul (ne_of_lt hmul)
          have hpc : 0 < dot p c := hc_of_ne hpw_ne
          have hpw : dot p (fun z => w z γ) < 0 := by nlinarith
          exact div_neg_of_neg_of_pos hpw hD_pos
