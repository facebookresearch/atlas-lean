/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.DelayedHollingIIIRicker

/-!
# Predator extinction and absolute stability in the delayed Holling III–Ricker model

Mejías and Sepúlveda study the delayed predator–prey model of
`Domains.Biology.Ecology.DelayedHollingIIIRicker`. The statements below are:

* `existsUnique_nonneg_solution`: a nonnegative initial history has a unique nonnegative solution
  on `[-τ, ∞)`;
* `exists_positive_equilibrium_iff`: a positive equilibrium exists exactly when
  `γ K² / (a² + K²) > β`;
* `predatorFree_absolutelyStable`: under (H1), the predator-free equilibrium `(K, 0)` is
  asymptotically stable for every delay;
* `tendsto_predatorFree`: if `β > γ`, every solution with a positive history tends to `(K, 0)`;
* `charFun_eq`: the characteristic function of the linearization at a positive equilibrium has the
  coefficients `m`, `n`, `p`, `q` of the source, with the corrected `q`;
* `positiveEquilibrium_absolutelyStable`: under (H2), (H3) and (H4), a positive equilibrium is
  asymptotically stable for every delay (the source's further hypotheses follow).

The source's statement of the stability switches of the positive equilibrium (its Theorem 4 b) is
not stated: under (H2)–(H4) its hypothesis `2 p + n² - m² > 2 √(p² - q²)` never holds.

## References

* W. Mejías and D. Sepúlveda, *Stability of a delayed predator-prey model for Puma concolor*,
  Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
  (arXiv:2407.07904v2): Theorems 1 to 4 and Section 3.2.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.DelayedHollingIIIRickerWanted

open Set Filter Topology
open Domains.Biology.Ecology.DelayedHollingIIIRicker
open MathlibExt.Analysis.ODE.DiscreteDelay

/-- **Existence and uniqueness of nonnegative solutions** (Mejías–Sepúlveda, Theorem 1). For every
continuous nonnegative history `φ` on `[-τ, 0]` the system has a nonnegative solution on
`[-τ, ∞)` with that history, and it is the only nonnegative one.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.1, Theorem 1). -/
theorem_wanted existsUnique_nonneg_solution (P : Params) (hP : P.Admissible) {τ : ℝ} (hτ : 0 ≤ τ)
    (φ : ℝ → ℝ × ℝ) (hφ : ContinuousOn φ (Icc (-τ) 0))
    (hφ0 : ∀ s ∈ Icc (-τ) 0, 0 ≤ (φ s).1 ∧ 0 ≤ (φ s).2) :
    ∃ z : ℝ → ℝ × ℝ, IsDelaySolution P.rhs (fun _ : Unit => τ) τ φ z ∧
      (∀ t, -τ ≤ t → 0 ≤ (z t).1 ∧ 0 ≤ (z t).2) ∧
      ∀ z' : ℝ → ℝ × ℝ, IsDelaySolution P.rhs (fun _ : Unit => τ) τ φ z' →
        (∀ t, -τ ≤ t → 0 ≤ (z' t).1 ∧ 0 ≤ (z' t).2) → EqOn z' z (Ici (-τ))

/-- **Existence of a positive equilibrium** (Mejías–Sepúlveda, Section 3.2): the system has an
equilibrium with both coordinates positive exactly when `γ K² / (a² + K²) > β`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.2, "Equilibrium points", condition (3.8)). -/
theorem_wanted exists_positive_equilibrium_iff (P : Params) (hP : P.Admissible) :
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ P.IsEquilibrium x y) ↔
      P.β < P.γ * P.K ^ 2 / (P.a ^ 2 + P.K ^ 2)

/-- **The predator-free equilibrium** (Mejías–Sepúlveda, Theorem 3). Under (H1),
`β > γ K² / (a² + K²)`, the equilibrium `(K, 0)` is locally asymptotically stable for every delay
`τ ≥ 0`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.1, Theorem 3). -/
theorem_wanted predatorFree_absolutelyStable (P : Params) (hP : P.Admissible) (h1 : P.H1) :
    P.IsAbsolutelyStable (P.K, 0)

/-- **Predator extinction** (Mejías–Sepúlveda, Theorem 2). If `β > γ`, every solution whose
history on `[-τ, 0]` is positive tends to `(K, 0)`, for every delay `τ ≥ 0`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.1, Theorem 2). -/
theorem_wanted tendsto_predatorFree (P : Params) (hP : P.Admissible) (hβ : P.γ < P.β) {τ : ℝ}
    (hτ : 0 ≤ τ) {z : ℝ → ℝ × ℝ} (hz : P.IsSolution τ z)
    (hpos : ∀ s ∈ Icc (-τ) 0, 0 < (z s).1 ∧ 0 < (z s).2) :
    Tendsto z atTop (𝓝 (P.K, 0))

/-- **The characteristic equation at a positive equilibrium** (Mejías–Sepúlveda, Theorem 4). At an
equilibrium `(x, y)` with `x, y > 0` the characteristic function of the linearization is
`λ² + m λ + n λ e^{-λ τ} + p + q e^{-λ τ}`, with `m`, `n`, `p` and `q` as in
`Params.coeffM`, `coeffN`, `coeffP` and `coeffQ`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.2, Theorem 4, proof). -/
theorem_wanted charFun_eq (P : Params) (hP : P.Admissible) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : P.IsEquilibrium x y) (τ : ℝ) (lam : ℂ) :
    P.charFun x y τ lam = lam ^ 2 + P.coeffM x * lam +
      P.coeffN y * lam * Complex.exp (-lam * τ) + P.coeffP x +
      P.coeffQ x y * Complex.exp (-lam * τ)

/-- **Absolute stability of the positive equilibrium** (Mejías–Sepúlveda, Theorem 4 a). If
`(x, y)` is a positive equilibrium satisfying (H2), (H3) and (H4), then it is locally asymptotically
stable for every delay `τ ≥ 0`. The hypotheses `γ K² / (a² + K²) > β` and `2 p + n² - m² < 0` of
the source follow from the others (the first from `x < K`, the second from (H3) and (H4)); they are
kept because the source states them.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.2, Theorem 4 a). -/
theorem_wanted positiveEquilibrium_absolutelyStable (P : Params) (hP : P.Admissible) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (he : P.IsEquilibrium x y)
    (_hK : P.β < P.γ * P.K ^ 2 / (P.a ^ 2 + P.K ^ 2)) (h2 : P.H2 x y) (h3 : P.H3 x y)
    (h4 : P.H4 x y)
    (_ha : 2 * P.coeffP x + P.coeffN y ^ 2 - P.coeffM x ^ 2 < 0) :
    P.IsAbsolutelyStable (x, y)

end WantedExt.Biology.Ecology.DelayedHollingIIIRickerWanted
