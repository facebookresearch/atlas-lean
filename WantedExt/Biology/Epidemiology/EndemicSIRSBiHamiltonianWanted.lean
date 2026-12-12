/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.CompartmentalHamiltonian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bi-Hamiltonian structure and exact solution of the endemic SIRS model

The endemic SIRS model `S' = -β S I + μ I`, `I' = β S I - (α + μ) I`, `R' = α I` is Hamiltonian
for two compatible Poisson structures, and the second Hamiltonian gives a first integral from
which the solution is found by one quadrature.

The coordinate Poisson condition `IsPoisson`, the induced bracket `poissonBracket`, the
fundamental brackets `poissonMatrix` and the total population `hamiltonian` are those of
`Domains.Biology.Epidemiology.CompartmentalHamiltonian`, which proves that every compartmental
model with conserved population is Hamiltonian for the first structure.

Source: A. Ballesteros, A. Blasco and I. Gutierrez-Sagredo, "Hamiltonian structure of
compartmental epidemiological models", Physica D 413 (2020), 132656,
https://doi.org/10.1016/j.physd.2020.132656, Section 6.1, Proposition 5 and Example 5.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.EndemicSIRSBiHamiltonianWanted

open Domains.Biology.Epidemiology.CompartmentalHamiltonian

/-- **Bi-Hamiltonian structure and exact solution of the endemic SIRS model.** Let `α β μ : ℝ`
with `β ≠ 0`. The sign conditions `α, β > 0`, `μ ≥ 0` and the nonnegativity of the
compartments are not assumed. Index the coordinates of `x : Fin 3 → ℝ` as `S = x 0`, `I = x 1`,
`R = x 2`, and put `g = -β S I + μ I = -(β S - μ) I`. The vector field of the model is
`(g, β S I - (α + μ) I, α I)`, a function of `(S, I)`.

*Poisson structures.* Let `B₁ = poissonMatrix 2 rate` be the first structure, with
`{S, I}₁ = 0`, `{S, R}₁ = g`, `{I, R}₁ = β S I - (α + μ) I`. Let `B₂` be the structure with
`{S, I}₂ = g`, `{S, R}₂ = -g`, `{I, R}₂ = g` (extended by skew-symmetry). Then:

* `B₁` and `B₂` are Poisson on all of `ℝ³` (`IsPoisson`), and so is their sum `B₁ + B₂`;
* `{x^i, H₁}₁` is the `i`-th component of the vector field, where `H₁ = S + I + R` is the total
  population (`hamiltonian 3`);
* on the region `β S > μ`, `{x^i, H₂}₂` is the `i`-th component of the vector field, where
  `H₂ = -R - (α / β) log (β S - μ)`;
* `H₁` is a Casimir of `B₂`: `{H₁, k}₂ = 0` for every function `k`.

The sign of the logarithm in `H₂` is the one for which Hamilton's equations reproduce the
model; Eq. (52) of the source, as printed, has the opposite sign there.

*Exact solution.* Let `S I R : ℝ → ℝ` solve the model on a set `J ⊆ ℝ` that is an interval
containing `0` (the equations hold, as derivatives within `J`, at every `t ∈ J`), with
`β S(t) > μ` for every `t ∈ J`, `R(0) = 0`, `I(0) = 1 - S(0)` and `S(0) < 1` (that is,
`I(0) > 0`; if `S(0) = 1` the solution is stationary, `S ≡ S(0)`, and the quadrature below
cannot recover `t`). Then `C = R + (α / β) log (β S - μ)` has derivative `0` along the solution
on `J`, and for every `t ∈ J`
`R(t) = (α / β) log ((β S(0) - μ) / (β S(t) - μ))`, `I(t) = 1 - S(t) - R(t)` and
`t = ∫_{S(0)}^{S(t)} dζ / (-(β ζ - μ) (1 - ζ - (α / β) log ((β S(0) - μ) / (β ζ - μ))))`,
so that `S` is the inverse function of this quadrature. For `μ = 0` this is the exact solution
of the Kermack–McKendrick SIR model.

Source: A. Ballesteros, A. Blasco and I. Gutierrez-Sagredo, "Hamiltonian structure of
compartmental epidemiological models", Physica D 413 (2020), 132656,
https://doi.org/10.1016/j.physd.2020.132656, Proposition 5 and Example 5. -/
theorem_wanted endemicSIRS_biHamiltonian_exactSolution (α β μ : ℝ) (hβ : β ≠ 0) :
    let g : (Fin 3 → ℝ) → ℝ := fun x => -β * x 0 * x 1 + μ * x 1
    let rate : (Fin 2 → ℝ) → Fin 3 → ℝ := fun y =>
      ![-β * y 0 * y 1 + μ * y 1, β * y 0 * y 1 - (α + μ) * y 1, α * y 1]
    let B₁ : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ := poissonMatrix 2 rate
    let B₂ : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ := fun x =>
      ![![0, g x, -g x], ![-g x, 0, g x], ![g x, -g x, 0]]
    let H₂ : (Fin 3 → ℝ) → ℝ := fun x => -x 2 - α / β * Real.log (β * x 0 - μ)
    (IsPoisson 3 B₁ ∧ IsPoisson 3 B₂ ∧ IsPoisson 3 (fun x i j => B₁ x i j + B₂ x i j)) ∧
    (∀ x i, poissonBracket 3 B₁ (fun y => y i) (hamiltonian 3) x = rate (Fin.init x) i) ∧
    (∀ x, μ < β * x 0 → ∀ i, poissonBracket 3 B₂ (fun y => y i) H₂ x = rate (Fin.init x) i) ∧
    (∀ k x, poissonBracket 3 B₂ (hamiltonian 3) k x = 0) ∧
    ∀ (S I R : ℝ → ℝ) (J : Set ℝ), J.OrdConnected → 0 ∈ J →
      (∀ t ∈ J, HasDerivWithinAt S (-β * S t * I t + μ * I t) J t ∧
        HasDerivWithinAt I (β * S t * I t - (α + μ) * I t) J t ∧
        HasDerivWithinAt R (α * I t) J t) →
      (∀ t ∈ J, μ < β * S t) → S 0 < 1 → I 0 = 1 - S 0 → R 0 = 0 →
      (∀ t ∈ J, HasDerivWithinAt (fun s => R s + α / β * Real.log (β * S s - μ)) 0 J t) ∧
      ∀ t ∈ J, R t = α / β * Real.log ((β * S 0 - μ) / (β * S t - μ)) ∧
        I t = 1 - S t - R t ∧
        t = ∫ ζ in S 0..S t, 1 / (-(β * ζ - μ) *
          (1 - ζ - α / β * Real.log ((β * S 0 - μ) / (β * ζ - μ))))

end WantedExt.Biology.Epidemiology.EndemicSIRSBiHamiltonianWanted
