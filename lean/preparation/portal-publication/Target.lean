import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (m N : ℕ) (σ : Fin m → Fin m) (κ : Fin m → ℝ) (K : ℝ)
    (A B : Fin N → Fin m → ℝ) (f : Fin N → ℝ → ℝ),
    0 < m →
    Function.Involutive σ →
    (∀ z, 0 < κ z) →
    (∀ z, κ z * κ (σ z) = K) →
    LinearIndependent ℝ (fun z : Fin m => fun ν : Fin N => A ν z) →
    (∀ ν z, B ν z = κ z * A ν (σ z)) →
    LinearIndependent ℝ (fun ν : Fin N => fun t : Set.Ioo (0 : ℝ) 1 => f ν t.1) →
    (∀ ν, DifferentiableOn ℝ (f ν) (Set.Ioo 0 1)) →
    let u : Fin m → ℝ → ℝ := fun z t =>
      Finset.univ.sum (fun ν => f ν t * A ν z)
    let s : Fin m → ℝ → ℝ := fun z t =>
      Finset.univ.sum (fun ν => f ν t * (A ν z + B ν z))
    let invariant : ℝ := 1 / (1 + Real.sqrt K)
    let w : Fin m → ℝ → ℝ := fun z t => u z t - invariant * s z t
    let dot : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun p x =>
      Finset.univ.sum (fun z => p z * x z)
    let probability : (Fin m → ℝ) → Prop := fun p =>
      (∀ z, 0 ≤ p z) ∧ (Finset.univ.sum (fun z => p z)) = 1
    let neutral : (Fin m → ℝ) → Prop := fun p =>
      ∀ z, Real.sqrt K * p (σ z) = κ z * p z
    (∀ z (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 → 0 < s z t) →
    ∀ (pStar : Fin m → ℝ), probability pStar → (∀ z, 0 < pStar z) → neutral pStar →
    ∀ (γ : ℝ), γ ∈ Set.Ioo (0 : ℝ) 1 →
      let wRate : Fin m → ℝ := fun z => deriv (w z) γ
      let sRate : Fin m → ℝ := fun z => deriv (s z) γ
      (∀ (p : Fin m → ℝ), probability p → ¬ neutral p →
        let geometric := dot (fun z => p z - pStar z)
          (fun z => w z γ / dot pStar (fun j => s j γ))
        let analytic := deriv (fun t => dot p (fun z => u z t) / dot p (fun z => s z t)) γ
        (0 < geometric ↔ 0 < analytic) ∧ (geometric < 0 ↔ analytic < 0)) ↔
      (((∀ z, w z γ = 0) ∧ (∀ z, wRate z = 0)) ∨
        ((∃ z, w z γ ≠ 0) ∧
          ∃ scale : ℝ,
            (∀ z, wRate z = scale * w z γ) ∧
            (∀ z, 0 ≤ scale * s z γ - sRate z) ∧
            (∀ z, w z γ ≠ 0 → 0 < scale * s z γ - sRate z)))
