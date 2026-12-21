/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ActiveControlNetworkSIS
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Transcritical onset of endemic equilibria in the network actively controlled SIS model

Bizyaeva, Ordorica Arango, Zhou, Levin and Leonard study the network actSIS model of
`Domains.Biology.Epidemiology.ActiveControlNetworkSIS`. The statements below are:

* `cube_forwardInvariant`: the cube `[0, 1]^{2N}` is forward invariant;
* `isLocallyExponentiallyStable_origin_of_lt_betaStar`,
  `isUnstableInCube_origin_of_betaStar_lt`: the infection-free equilibrium is locally
  exponentially stable for `β̄ < β̄*` and unstable for `β̄ > β̄*`;
* `exists_endemicBranch`: for irreducible `A` and `K₁ ≠ 0`, a branch of endemic equilibria emerges
  from the origin at `β̄ = β̄*`, tangent to `(v*, Δ̂⁻¹ Â v*)`, and it contains every equilibrium
  with nonnegative infected fractions near `(β̄*, 0)` other than the origin; for `K₁ < 0` the
  branch exists for `β̄ > β̄*` and is locally exponentially stable, for `K₁ > 0` it exists for
  `β̄ < β̄*` and is unstable;
* `betaStar_eq_of_const`, `mulVec_eq_of_const`: for equal recovery rates `δ` and `α_j(0) = 1`,
  `β̄* = δ / λ_max(A)` and `v*` is a Perron–Frobenius eigenvector of `A`.

That `K₁ < 0` when every `α_j'(0) ≤ 0` is `Params.K₁_neg_of_deriv_α_nonpos`, proved in the
`Domains` module.

## Conventions

The coefficient `K₁` is the page's, with the factor `1` (not the source's printed `2`) on its second
term: along `(v*, Δ̂⁻¹ Â v*)` the quadratic part of `(1 - p_i) β̄ α_i(p_{si}) (A p)_i` contains the
term `-v_i α_i(0) (A v)_i` once, from the factor `1 - p_i`. With a factor `2` the sign of `K₁` can
be wrong: for one population and `α(p) = 0.4 + 0.6 p` the printed coefficient is
`0.6 - 0.8 < 0`, yet the equilibria satisfy `β̄ = δ / (0.4 + 0.2 p - 0.6 p²) < β̄* = 2.5 δ` for
`0 < p < 1 / 3`, so the branch is subcritical, as `K₁ = 0.6 - 0.4 > 0` says.

The instability of the origin concerns initial states in the cube, since the origin lies on its
boundary, and that of the endemic equilibria all initial states near them, since they lie in its
interior. The branch is the family `ε ↦ (b ε, p ε)` for `ε > 0` small, with `p ε / ε → v*`. The
irreducibility of `Â` is not needed in any statement (the perceived levels follow the infected
fractions linearly), nor is that of `A` for the stability below the threshold and for the
Perron–Frobenius statements.

## References

* A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, *Active risk aversion in
  SIS epidemics on networks*, 2024 American Control Conference (ACC), IEEE, 2024, 4428–4433,
  doi:10.23919/acc60939.2024.10644997 (arXiv:2311.02204): Theorems IV.1 and IV.2 and
  Corollary IV.1.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ActiveControlNetworkSISWanted

open Domains.Biology.Epidemiology.ActiveControlNetworkSIS MathlibExt.Analysis.ODE Set Filter
open scoped Topology
open Matrix

/-- **Forward invariance of the cube** (Theorem IV.1 of Bizyaeva et al.). For `β̄ > 0`, every
forward solution that starts in `[0, 1]^{2N}` stays there.

Source: A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, "Active risk
aversion in SIS epidemics on networks", 2024 American Control Conference, IEEE, 2024, 4428–4433,
Theorem IV.1 (doi:10.23919/acc60939.2024.10644997, arXiv:2311.02204). -/
theorem_wanted cube_forwardInvariant {N : ℕ} (P : Params N) {β : ℝ} (hβ : 0 < β)
    {x : ℝ → (Fin N → ℝ) × (Fin N → ℝ)} (hx : IsForwardSolution (P.field β) x)
    (h0 : ∀ j, (x 0).1 j ∈ Icc (0 : ℝ) 1 ∧ (x 0).2 j ∈ Icc (0 : ℝ) 1) :
    ∀ t, 0 ≤ t → ∀ j, (x t).1 j ∈ Icc (0 : ℝ) 1 ∧ (x t).2 j ∈ Icc (0 : ℝ) 1

/-- **The infection-free equilibrium below the threshold** (Theorem IV.2, part 1). If
`0 < β̄ < β̄* = 1 / R₀(Ã, D)`, the origin is locally exponentially stable. The source assumes the
contact and communication graphs irreducible, which this statement does not need.

Source: A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, "Active risk
aversion in SIS epidemics on networks", 2024 American Control Conference, IEEE, 2024, 4428–4433,
Theorem IV.2, part 1) (doi:10.23919/acc60939.2024.10644997, arXiv:2311.02204). -/
theorem_wanted isLocallyExponentiallyStable_origin_of_lt_betaStar {N : ℕ} (P : Params N)
    {β : ℝ} (hβ : 0 < β) (hlt : β < P.betaStar) :
    IsLocallyExponentiallyStable (P.field β) 0

/-- **The infection-free equilibrium above the threshold** (Theorem IV.2, part 1). If the contact
graph is irreducible, there is at least one population and `β̄ > β̄*`, the origin is unstable:
solutions starting in the cube arbitrarily close to it leave a fixed neighbourhood of it. (The
source assumes the communication graph irreducible too, which this statement does not need.)

Source: A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, "Active risk
aversion in SIS epidemics on networks", 2024 American Control Conference, IEEE, 2024, 4428–4433,
Theorem IV.2, part 1) (doi:10.23919/acc60939.2024.10644997, arXiv:2311.02204). -/
theorem_wanted isUnstableInCube_origin_of_betaStar_lt {N : ℕ} [NeZero N] (P : Params N)
    (hA : P.A.IsIrreducible) {β : ℝ} (hlt : P.betaStar < β) :
    Params.IsUnstableInCube (P.field β)

/-- **The transcritical bifurcation** (Theorem IV.2). Let the contact graph be irreducible, and let
`v*` and `w*` be positive right and left null vectors of `-D + β̄* Ã`. If `K₁ ≠ 0`, there are
`ε₀ > 0`, transmission rates `b ε` and infected fractions `p ε` for `0 < ε < ε₀` such that
`(p ε, Δ̂⁻¹ Â (p ε))` is an equilibrium with `p ε ≻ 0` at the transmission rate `b ε`, `b ε → β̄*`,
`p ε → 0` and `ε⁻¹ p ε → v*` as `ε → 0⁺`, so that the branch is tangent to `(v*, Δ̂⁻¹ Â v*)`; the
branch contains every equilibrium `(q, q_s)` with `q ≥ 0`, `q ≠ 0` at a transmission rate within
`r` of `β̄*` and at distance less than `r` from the origin, for some `r > 0`; if `K₁ < 0` the
branch lies at `b ε > β̄*` and its equilibria are locally exponentially stable; if `K₁ > 0` it
lies at `b ε < β̄*` and its equilibria are unstable.

Source: A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, "Active risk
aversion in SIS epidemics on networks", 2024 American Control Conference, IEEE, 2024, 4428–4433,
Theorem IV.2 (doi:10.23919/acc60939.2024.10644997, arXiv:2311.02204), whose statement has
`β̄ < 0` where `β̄ < β̄*` is meant. -/
theorem_wanted exists_endemicBranch {N : ℕ} (P : Params N) (hA : P.A.IsIrreducible)
    {v w : Fin N → ℝ} (hv0 : ∀ i, 0 < v i) (hw0 : ∀ i, 0 < w i)
    (hv : (-P.recoveryMatrix + P.betaStar • P.contactMatrix) *ᵥ v = 0)
    (hw : w ᵥ* (-P.recoveryMatrix + P.betaStar • P.contactMatrix) = 0) (hK : P.K₁ v w ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (b : ℝ → ℝ) (p : ℝ → Fin N → ℝ),
      (∀ ε ∈ Ioo 0 ε₀, 0 < b ε ∧ (∀ j, 0 < p ε j) ∧
        P.field (b ε) (p ε, P.perceived (p ε)) = 0) ∧
      Tendsto b (𝓝[>] 0) (𝓝 P.betaStar) ∧ Tendsto p (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε => ε⁻¹ • p ε) (𝓝[>] 0) (𝓝 v) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ (β' : ℝ) (q qs : Fin N → ℝ), |β' - P.betaStar| < r →
        ‖(q, qs)‖ < r → (∀ j, 0 ≤ q j) → q ≠ 0 → P.field β' (q, qs) = 0 →
          ∃ ε ∈ Ioo 0 ε₀, β' = b ε ∧ q = p ε ∧ qs = P.perceived (p ε)) ∧
      (P.K₁ v w < 0 → ∀ ε ∈ Ioo 0 ε₀, P.betaStar < b ε ∧
        IsLocallyExponentiallyStable (P.field (b ε)) (p ε, P.perceived (p ε))) ∧
      (0 < P.K₁ v w → ∀ ε ∈ Ioo 0 ε₀, b ε < P.betaStar ∧
        ¬ IsLyapunovStable (P.field (b ε)) (p ε, P.perceived (p ε)))

/-- **Equal recovery rates and `α_j(0) = 1`** (Corollary IV.1). If `δ_j = δ` and `α_j(0) = 1` for
all `j`, then `β̄* = δ / λ_max(A)`, where `λ_max(A)` is the largest eigenvalue of the symmetric
matrix `A`. The source assumes the contact graph irreducible, which this statement does not need.

Source: A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, "Active risk
aversion in SIS epidemics on networks", 2024 American Control Conference, IEEE, 2024, 4428–4433,
Corollary IV.1 (doi:10.23919/acc60939.2024.10644997, arXiv:2311.02204). -/
theorem_wanted betaStar_eq_of_const {N : ℕ} (P : Params N) {δ : ℝ}
    (hδ : ∀ j, P.δ j = δ) (hα : ∀ j, P.α j 0 = 1) :
    P.betaStar = δ / sSup (spectrum ℝ P.A)

/-- **The null vector is a Perron–Frobenius eigenvector** (Corollary IV.1). Under the hypotheses of
`betaStar_eq_of_const`, a positive right null vector `v*` of `-D + β̄* Ã` is an eigenvector of `A`
for its largest eigenvalue. The source assumes the contact graph irreducible, which this statement
does not need.

Source: A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, "Active risk
aversion in SIS epidemics on networks", 2024 American Control Conference, IEEE, 2024, 4428–4433,
Corollary IV.1 (doi:10.23919/acc60939.2024.10644997, arXiv:2311.02204). -/
theorem_wanted mulVec_eq_of_const {N : ℕ} (P : Params N) {δ : ℝ}
    (hδ : ∀ j, P.δ j = δ) (hα : ∀ j, P.α j 0 = 1) {v : Fin N → ℝ} (hv0 : ∀ i, 0 < v i)
    (hv : (-P.recoveryMatrix + P.betaStar • P.contactMatrix) *ᵥ v = 0) :
    P.A *ᵥ v = sSup (spectrum ℝ P.A) • v

end WantedExt.Biology.Epidemiology.ActiveControlNetworkSISWanted
