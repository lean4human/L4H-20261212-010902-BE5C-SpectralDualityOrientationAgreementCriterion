# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Agreement of the geometric and analytic signs in spectral duality structures

## Original statement

    For an arbitrary complete spectral duality structure under the stated analytic hypotheses, give a necessary and sufficient condition at each $\gamma\in(0,1)$ for
    $$
    \operatorname{sgn}\bigl\langle\pi-\pi^*,\psi(\gamma)\bigr\rangle
    =
    \operatorname{sgn}\bigl(\partial_\gamma C(\pi,\gamma)\bigr)
    \qquad\text{for every }\pi\in\overline{\Delta}\setminus\Sigma.
    $$
    The sign function takes the values $-1$, $0$, and $1$, so equality includes simultaneous vanishing. Probability vectors on the boundary are included.
    
    The Lean target asks to verify the following candidate criterion using the spectral sums and their derivatives at the chosen parameter. If $w(\gamma)=0$, the condition is $w'(\gamma)=0$. Otherwise, the condition is that a single real $\lambda$ satisfies
    $$
    w'_z(\gamma)=\lambda w_z(\gamma)
    \quad\text{and}\quad
    \lambda s_z(\gamma)-s'_z(\gamma)\ge0
    \qquad\text{for every }z\in Z,
    $$
    with strict inequality at every site with $w_z(\gamma)\ne0$. The required scalar in this case is determined by the ratio $w'_z(\gamma)/w_z(\gamma)$ at any site with $w_z(\gamma)\ne0$. Primes denote derivatives in the spectral parameter.

## Source or original work

    Juan Antonio Vega Coso, Axioms and internal rigidity of spectral duality structures, first arXiv version, October 2026. Section Nine, page eighteen, the Orientation paragraph.

## Definitions and assumptions

    Let $Z$ be a nonempty finite set of sites and let $\sigma:Z\to Z$ be an involution. A weight $\kappa:Z\to\mathbb R$ and a constant $K\in\mathbb R$ satisfy $\kappa(z)>0$ and $\kappa(z)\kappa(\sigma z)=K$ at every site. For the two families of real amplitudes $A_\nu,B_\nu:Z\to\mathbb R$, indexed by $1\le \nu\le N$, the columns $(A_\nu(z))_{\nu=1}^N$ are linearly independent as $z$ varies and $B_\nu(z)=\kappa(z)A_\nu(\sigma z)$ for every $\nu,z$.
    
    On $I=(0,1)$, the real spectral functions $f_\nu:I\to\mathbb R$ are linearly independent and differentiable. For each site and parameter put
    $$
    u_z(\gamma)=\sum_{\nu=1}^N f_\nu(\gamma)A_\nu(z),
    \qquad
    s_z(\gamma)=\sum_{\nu=1}^N f_\nu(\gamma)\bigl(A_\nu(z)+B_\nu(z)\bigr).
    $$
    Assume $s_z(\gamma)>0$ for every $z\in Z$ and $\gamma\in I$. Write $\langle\pi,x\rangle=\sum_{z\in Z}\pi_z x_z$ and use the closed probability simplex
    $$
    \overline{\Delta}=\Bigl\{\pi\in\mathbb R^Z:\ \pi_z\ge0\ \text{for all }z,\ \sum_{z\in Z}\pi_z=1\Bigr\}.
    $$
    Define the invariant level, the coupling, and the separatrix by
    $$
    C^*=\frac{1}{1+\sqrt K},
    \qquad
    C(\pi,\gamma)=\frac{\langle\pi,u(\gamma)\rangle}{\langle\pi,s(\gamma)\rangle},
    \qquad
    \Sigma=\bigl\{\pi\in\overline{\Delta}:\ \sqrt K\,\pi_{\sigma z}=\kappa(z)\pi_z\ \text{for all }z\bigr\}.
    $$
    Fix any $\pi^*\in\Sigma$ with $\pi^*_z>0$ for every site. Put $w_z(\gamma)=u_z(\gamma)-C^*s_z(\gamma)$ and $\psi(\gamma)=w(\gamma)/\langle\pi^*,s(\gamma)\rangle$.
