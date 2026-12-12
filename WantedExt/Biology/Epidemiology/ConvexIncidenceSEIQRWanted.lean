/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ConvexIncidenceSEIQR
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Reproduction number and disease-free stability for the convex-incidence SEIQR model

These statements concern the field of Khan et al.'s Eq. (1), which uses `1 + δI`. They do not
formalize the endemic calculation in §3.1, which changes the incidence factor to `1 − δI`.
-/

open Filter Topology
open Domains.Biology.Epidemiology.ConvexIncidenceSEIQR

namespace Domains.Biology.Epidemiology.ConvexIncidenceSEIQR.Rates

/-- For admissible rates, the basic reproduction number of the convex-incidence SEIQR model
is `λβb / ((η+μ+d₃)(λ+μ+d₂)(μ+ε+γ+d₁))`.

Source: A. Khan et al., [*Stability analysis and optimal control of covid-19 with convex incidence rate in Khyber Pakhtunkhawa (Pakistan)*](https://doi.org/10.1016/j.rinp.2020.103703),
Results in Physics 20 (2021), §2.1. -/
theorem_wanted r0_eq_formula (p : Rates) (hp : p.Admissible) :
    p.R0 = p.progression * p.β * p.b / (p.susceptibleExit * p.exposedExit * p.infectiousExit)

/-- For admissible rates with `R₀ < 1`, the disease-free state of Eq. (1) is an equilibrium
and is locally asymptotically stable: all sufficiently close initial states have a forward
solution, every forward solution starting sufficiently close stays in any prescribed
neighborhood, and every forward solution starting in some neighborhood tends to the equilibrium.
The local statement uses the polynomial field on real five-dimensional space.

Source: A. Khan et al., [*Stability analysis and optimal control of covid-19 with convex incidence rate in Khyber Pakhtunkhawa (Pakistan)*](https://doi.org/10.1016/j.rinp.2020.103703),
Results in Physics 20 (2021), §2.1 and §3, Theorem 1. -/
theorem_wanted diseaseFree_locallyAsymptoticallyStable (p : Rates) (hp : p.Admissible)
    (hR₀ : p.R0 < 1) :
    let Sol := fun x : ℝ → Fin 5 → ℝ => IsIntegralCurveOn x (fun _ => p.field) (Set.Ici 0)
    p.field p.diseaseFree = 0 ∧
    (∃ δ > 0, ∀ x₀ : Fin 5 → ℝ, dist x₀ p.diseaseFree < δ →
      ∃ x : ℝ → Fin 5 → ℝ, Sol x ∧ x 0 = x₀) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 5 → ℝ, Sol x → dist (x 0) p.diseaseFree < δ →
      ∀ t ≥ 0, dist (x t) p.diseaseFree < ε) ∧
    (∃ δ > 0, ∀ x : ℝ → Fin 5 → ℝ, Sol x → dist (x 0) p.diseaseFree < δ →
      Tendsto x atTop (𝓝 p.diseaseFree))

/-- At an endemic equilibrium `x` (a nonnegative state with positive infectious coordinate and
zero vector field), the characteristic polynomial of the full SEIQR Jacobian is that of the
`(S,E,I)` block multiplied by `X + (μ+τ)` and `X + μ`. Thus the two additional eigenvalues are
`−(μ+τ)` and `−μ`, with algebraic multiplicities.

Source: Khan et al. (2021), [§3.1, proof of Theorem 2](https://doi.org/10.1016/j.rinp.2020.103703),
identifies the two eigenvalues in the displayed endemic Jacobian.

The source does not give this polynomial identity for the plus-sign incidence of Eq. (1).
It follows from the same block structure: `Q` and `R` do not feed into `(S,E,I)`, and the
`(Q,R)` block is lower triangular in Eq. (1). No endemic existence or stability is asserted. -/
theorem_wanted endemicJacobian_charpoly (p : Rates) (x : Fin 5 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hI : 0 < x 2) (hEq : p.field x = 0) :
    let J : Matrix (Fin 5) (Fin 5) ℝ := LinearMap.toMatrix' (fderiv ℝ p.field x).toLinearMap
    let embed : Fin 3 → Fin 5 := Fin.castLE (by decide)
    J.charpoly = (J.submatrix embed embed).charpoly *
      (Polynomial.X + Polynomial.C (p.μ + p.τ)) * (Polynomial.X + Polynomial.C p.μ)

end Domains.Biology.Epidemiology.ConvexIncidenceSEIQR.Rates
