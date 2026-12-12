/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Hastings–Murray existence theorem for periodic oscillations in the Oregonator

The dimensionless Field–Noyes (Oregonator) model of the Belousov–Zhabotinsky reaction,
`ẋ = s (y - x y + x - q x²)`, `ẏ = (f z - y - x y) / s`, `ż = w (x - z)` with `s, w, f > 0` and
`0 < q < 1`, has the positively invariant box
`B = [1, q⁻¹] × [f q / (1 + q), f / (2 q)] × [1, q⁻¹]` and a unique equilibrium `p` in the open
positive octant, which lies in `B`. Hastings and Murray proved that for every `s, w, f > 0`
there is `q₀(s, w, f) ∈ (0, 1)` such that for `0 < q < q₀`, whenever the Jacobian at `p` has one
negative real eigenvalue and two eigenvalues with positive real part, the system has a
nonconstant periodic solution contained in `B`.

Conventions: states are `u : Fin 3 → ℝ` with `u 0 = x` (scaled `HBrO₂`), `u 1 = y` (scaled
`Br⁻`) and `u 2 = z` (scaled oxidized catalyst). A Jacobian is the matrix of partial
derivatives; eigenvalues are counted with algebraic multiplicity via a factorization of the
complexified characteristic polynomial. Uniqueness and stability of the periodic orbit are not
claimed.

Sources: S. P. Hastings and J. D. Murray, *The existence of oscillatory solutions in the
Field–Noyes model for the Belousov–Zhabotinskii reaction*, SIAM Journal on Applied Mathematics
28 (1975), no. 3, 678–688, https://doi.org/10.1137/0128057.
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

/-- The Oregonator vector field
`(s (y - x y + x - q x²), (f z - y - x y) / s, w (x - z))` at `u = (x, y, z)`.

Sources: S. P. Hastings and J. D. Murray, SIAM J. Appl. Math. 28 (1975), 678–688,
https://doi.org/10.1137/0128057. -/
noncomputable def oregonatorField (s w f q : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![s * (u 1 - u 0 * u 1 + u 0 - q * u 0 ^ 2), (f * u 2 - u 1 - u 0 * u 1) / s,
    w * (u 0 - u 2)]

/-- The box `B = [1, q⁻¹] × [f q / (1 + q), f / (2 q)] × [1, q⁻¹]`.

Sources: S. P. Hastings and J. D. Murray, SIAM J. Appl. Math. 28 (1975), 678–688,
https://doi.org/10.1137/0128057. -/
def oregonatorBox (f q : ℝ) : Set (Fin 3 → ℝ) :=
  {u | 1 ≤ u 0 ∧ u 0 ≤ q⁻¹ ∧ f * q / (1 + q) ≤ u 1 ∧ u 1 ≤ f / (2 * q) ∧
    1 ≤ u 2 ∧ u 2 ≤ q⁻¹}

/-- `J` is the Jacobian (matrix of partial derivatives `J i k = ∂F_i/∂u_k`) of the Oregonator
vector field at `p`.

Sources: S. P. Hastings and J. D. Murray, SIAM J. Appl. Math. 28 (1975), 678–688,
https://doi.org/10.1137/0128057. -/
def OregonatorIsJacobian (s w f q : ℝ) (p : Fin 3 → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    Prop :=
  ∀ i k : Fin 3,
    HasDerivAt (fun t : ℝ ↦ oregonatorField s w f q (Function.update p k t) i) (J i k) (p k)

/-- Basic facts on the Oregonator for `s, w, f > 0` and `0 < q < 1`: the box `B` is positively
invariant (every forward solution starting in `B` stays in `B`); a point `p` of the open
positive octant is an equilibrium iff `z = x`, `y = f x / (1 + x)` and
`q x² + (f + q - 1) x - (1 + f) = 0`; and there is exactly one equilibrium in the open positive
octant, which lies in `B`.

Sources: S. P. Hastings and J. D. Murray, *The existence of oscillatory solutions in the
Field–Noyes model for the Belousov–Zhabotinskii reaction*, SIAM J. Appl. Math. 28 (1975),
678–688, https://doi.org/10.1137/0128057. -/
public theorem_wanted oregonator_box_invariant_and_unique_equilibrium (s w f q : ℝ) :
    0 < s → 0 < w → 0 < f → 0 < q → q < 1 →
      (∀ u : ℝ → Fin 3 → ℝ,
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (oregonatorField s w f q (u t)) (Set.Ici (0 : ℝ)) t) →
          u 0 ∈ oregonatorBox f q → ∀ t : ℝ, 0 ≤ t → u t ∈ oregonatorBox f q) ∧
      (∀ p : Fin 3 → ℝ, (∀ i, 0 < p i) →
        (oregonatorField s w f q p = 0 ↔
          p 2 = p 0 ∧ p 1 = f * p 0 / (1 + p 0) ∧
            q * p 0 ^ 2 + (f + q - 1) * p 0 - (1 + f) = 0)) ∧
      ∃ p : Fin 3 → ℝ, ((∀ i, 0 < p i) ∧ oregonatorField s w f q p = 0) ∧
        p ∈ oregonatorBox f q ∧
        ∀ p' : Fin 3 → ℝ, (∀ i, 0 < p' i) → oregonatorField s w f q p' = 0 → p' = p

/-- Hastings–Murray: for all `s, w, f > 0` there is `q₀ ∈ (0, 1)` such that for every
`q ∈ (0, q₀)` the following holds. If `p` is the equilibrium of the Oregonator in the open
positive octant and its Jacobian `J` has eigenvalues `μ₁, μ₂, μ₃` (with multiplicity) with
`μ₁` real and negative and `Re μ₂, Re μ₃ > 0`, then there is a nonconstant periodic solution
`u` of the Oregonator, defined for all times, with `u(t) ∈ B` for all `t`.

Sources: S. P. Hastings and J. D. Murray, *The existence of oscillatory solutions in the
Field–Noyes model for the Belousov–Zhabotinskii reaction*, SIAM J. Appl. Math. 28 (1975),
678–688, https://doi.org/10.1137/0128057. -/
public theorem_wanted oregonator_periodic_orbit_exists :
    ∀ s w f : ℝ, 0 < s → 0 < w → 0 < f →
      ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, 0 < q → q < q₀ →
        ∀ p : Fin 3 → ℝ, (∀ i, 0 < p i) → oregonatorField s w f q p = 0 →
          ∀ J : Matrix (Fin 3) (Fin 3) ℝ, OregonatorIsJacobian s w f q p J →
            (∃ μ₁ μ₂ μ₃ : ℂ, J.charpoly.map (algebraMap ℝ ℂ) =
                (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) *
                  (Polynomial.X - Polynomial.C μ₃) ∧
              μ₁.im = 0 ∧ μ₁.re < 0 ∧ 0 < μ₂.re ∧ 0 < μ₃.re) →
            ∃ u : ℝ → Fin 3 → ℝ, (∀ t : ℝ, HasDerivAt u (oregonatorField s w f q (u t)) t) ∧
              (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, u (t + T) = u t) ∧
              (∃ t₁ t₂ : ℝ, u t₁ ≠ u t₂) ∧
              ∀ t : ℝ, u t ∈ oregonatorBox f q

end WantedExt.Chemistry.StoichiometricKinetics
