/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.TwoDoseMeaslesThreshold
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

namespace WantedExt.Biology.TwoDoseMeaslesEndemicWanted

open WantedExt.Biology.TwoDoseMeaslesThresholdWanted
open Polynomial

/-- **Endemic state of the two-dose SVEIR measles model.** In the coordinate order
`(S, V₁, V₂, E, I)`: `S* = (α+μ)(γ+δ+μ)/(αβ)`, `V₁* = ηS*/(ρ+σ+μ)`,
`V₂* = σηS*/((ω+μ)(ρ+σ+μ))`, `E* = (γ+δ+μ)I*/α` and `I* = (R₀ − 1)D/(β(ρ+σ+μ))`, where
`D = (η+μ)(ρ+σ+μ) − ρη` and `R₀` is the model's reproduction number. This corrects
Kuddus, Mohiuddin and Rahman (2021), Eq. (15), which prints `ρ+δ+μ` for `ρ+σ+μ` in `V₁*`
and `V₂*` and omits the factor `1/β` in `E*` and `I*`. -/
noncomputable def endemicState (P : Params) : State :=
  let S := (P.α + P.μ) * (P.γ + P.δ + P.μ) / (P.α * P.β)
  let I := (P.R0 - 1) * P.D / (P.β * (P.ρ + P.σ + P.μ))
  ![S,
    P.η * S / (P.ρ + P.σ + P.μ),
    P.σ * P.η * S / ((P.ω + P.μ) * (P.ρ + P.σ + P.μ)),
    (P.γ + P.δ + P.μ) * I / P.α,
    I]

/-- The Jacobian of the model's vector field in the standard coordinate basis. -/
noncomputable def jacobian (P : Params) (x : State) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => (fderiv ℝ P.field x (Pi.single j 1)) i

/-- **Monic quartic with given coefficients.** The polynomial
`X⁴ + a₃X³ + a₂X² + a₁X + a₀` with real coefficients `a₀, a₁, a₂, a₃`. -/
noncomputable def endemicQuartic (a₀ a₁ a₂ a₃ : ℝ) : Polynomial ℝ :=
  X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀

/-- **Endemic equilibrium of the two-dose SVEIR measles model.** For positive
`N, μ, η, ρ, σ, ω, β, α, γ` and nonnegative `δ`, an equilibrium with `I > 0`
exists exactly when the next-generation reproduction number exceeds one, and is
unique. Its coordinates are `endemicState`; in particular `S* = S⁰ / R₀`.
The vaccination denominators use `ρ + σ + μ`, and both `I*` and `E*` include the
factor `1 / β`, correcting the source's Eq. (15).

At this equilibrium the characteristic polynomial factors into `λ + ω + μ`
and a monic quartic with strictly positive coefficients and the displayed
constant and cubic coefficients. Its complex spectrum consists of `-(ω + μ)`
and the quartic's roots. The additional hypothesis `ρ > 0` matches the source's
setting, since `Params.Admissible` also permits `ρ = 0`.

Coefficient positivity alone does not establish local asymptotic stability.
The quartic Routh–Hurwitz conditions additionally require `a₃ * a₂ > a₁` and
`a₃ * a₂ * a₁ > a₁ ^ 2 + a₃ ^ 2 * a₀`; these inequalities are not checked in
the source and no stability conclusion is asserted here.

Source: M. A. Kuddus, M. Mohiuddin and A. Rahman, "Mathematical analysis of a
measles transmission dynamics model in Bangladesh with double dose vaccination",
Scientific Reports 11 (2021), 16571, Eq. (15), Lemma 2 and Eqs. (16)–(17).
https://doi.org/10.1038/s41598-021-95913-8 -/
public theorem_wanted endemic_equilibrium (P : Params) (hP : P.Admissible)
    (hρ : 0 < P.ρ) :
    0 < P.D ∧
    P.R0 = P.α * P.β * P.diseaseFree 0 /
      ((P.α + P.μ) * (P.γ + P.δ + P.μ)) ∧
    ((∃ e : State, P.field e = 0 ∧ 0 < e 4) ↔ 1 < P.R0) ∧
    (∀ e : State, P.field e = 0 → 0 < e 4 → e = endemicState P) ∧
    (1 < P.R0 →
      P.field (endemicState P) = 0 ∧
      0 < endemicState P 4 ∧
      endemicState P ∈ P.feasible ∧
      endemicState P 0 = P.diseaseFree 0 / P.R0 ∧
      ∃ a₀ a₁ a₂ a₃ : ℝ,
        0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
        (jacobian P (endemicState P)).charpoly =
          (X + C (P.ω + P.μ)) * endemicQuartic a₀ a₁ a₂ a₃ ∧
        a₀ = P.β * (P.α + P.μ) * (P.γ + P.δ + P.μ) *
          (P.ρ + P.σ + P.μ) * endemicState P 4 ∧
        a₃ = P.β * endemicState P 4 + (P.η + P.μ) + (P.ρ + P.σ + P.μ) +
          (P.α + P.μ) + (P.γ + P.δ + P.μ) ∧
        spectrum ℂ ((jacobian P (endemicState P)).map (algebraMap ℝ ℂ)) =
          {-((P.ω + P.μ : ℝ) : ℂ)} ∪
            {z : ℂ | ((endemicQuartic a₀ a₁ a₂ a₃).map (algebraMap ℝ ℂ)).IsRoot z})

end WantedExt.Biology.TwoDoseMeaslesEndemicWanted
