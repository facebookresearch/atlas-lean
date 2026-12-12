/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Ring.Periodic

/-!
# The periodically forced SIR model

The fractions `S`, `I` and `R` of a population that are susceptible, infective and recovered obey

* `S' = μ (1 - S) - β(t) S I`,
* `I' = β(t) S I - (γ + μ) I`,
* `R' = γ I - μ R`,

with the birth and death rate `μ > 0`, the recovery rate `γ > 0` and the seasonal contact rate
`β`, a positive continuous `T`-periodic function (`T` is the period, a year). The basic
reproduction number uses the mean contact rate `β̄ = (1 / T) ∫₀ᵀ β`: `R₀ = β̄ / (γ + μ)`.

## Main definitions

* `Params`, `Params.IsValid`: the parameters and their ranges.
* `Params.meanContactRate`, `Params.R₀`: `β̄` and `R₀ = β̄ / (γ + μ)`.
* `Params.IsSolution`: a solution of the system on `[0, ∞)`.

## Main results

* `Params.meanContactRate_pos`, `Params.R₀_pos`: for parameters in their ranges, `β̄ > 0` and
  `R₀ > 0`.
* `Params.isSolution_diseaseFree`: `(S, I, R) = (1, 0, 0)` is a solution.

## References

* G. Katriel, *Existence of periodic solutions for the periodically forced SIR model*,
  arXiv:1307.5050, <https://doi.org/10.48550/arXiv.1307.5050>; Journal of Mathematical Sciences 201
  (2014), 335–342, <https://doi.org/10.1007/s10958-014-1993-x>: Section 1.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SeasonallyForcedSIR

open Set MeasureTheory

/-- The parameters of the model: the birth and death rate `μ`, the recovery rate `γ`, the period
`T` and the contact rate `β`.

Source: G. Katriel, arXiv:1307.5050v1, Section 1, equations (1)–(3). -/
structure Params where
  /-- The birth and death rate `μ`. -/
  μ : ℝ
  /-- The recovery rate `γ`. -/
  γ : ℝ
  /-- The period `T` of the contact rate. -/
  T : ℝ
  /-- The contact rate `β(t)`. -/
  β : ℝ → ℝ

/-- The ranges of the parameters: `μ`, `γ` and the period `T` are positive and the contact rate is
a positive continuous `T`-periodic function.

Source: G. Katriel, arXiv:1307.5050v1, Section 1, equations (1)–(3). -/
structure Params.IsValid (p : Params) : Prop where
  /-- `μ > 0`. -/
  μ_pos : 0 < p.μ
  /-- `γ > 0`. -/
  γ_pos : 0 < p.γ
  /-- `T > 0`. -/
  T_pos : 0 < p.T
  /-- `β` is continuous. -/
  β_continuous : Continuous p.β
  /-- `β(t) > 0`. -/
  β_pos : ∀ t, 0 < p.β t
  /-- `β` is `T`-periodic. -/
  β_periodic : Function.Periodic p.β p.T

/-- The mean contact rate `β̄ = (1 / T) ∫₀ᵀ β(t) dt`.

Source: G. Katriel, arXiv:1307.5050v1, Section 1, equations (1)–(3) and the definition of `β̄` in
observation (i). -/
noncomputable def Params.meanContactRate (p : Params) : ℝ :=
  (∫ t in (0 : ℝ)..p.T, p.β t) / p.T

/-- The **basic reproduction number** with the time-averaged contact rate,
`R₀ = β̄ / (γ + μ)`.

Source: G. Katriel, arXiv:1307.5050v1, Section 1, equations (1)–(3), observation (i). -/
noncomputable def Params.R₀ (p : Params) : ℝ :=
  p.meanContactRate / (p.γ + p.μ)

/-- A **solution** `(S, I, R)` on `[0, ∞)` of the periodically forced SIR model: the three
functions are continuous on `[0, ∞)` and have at every `t ≥ 0` the right derivatives
`μ (1 - S) - β(t) S I`, `β(t) S I - (γ + μ) I` and `γ I - μ R`. The source does not fix the
notion of solution; the right-derivative notion on `[0, ∞)` is a choice made here.

Source: G. Katriel, arXiv:1307.5050v1, Section 1, equations (1)–(3). -/
def Params.IsSolution (p : Params) (S I R : ℝ → ℝ) : Prop :=
  ContinuousOn S (Ici 0) ∧ ContinuousOn I (Ici 0) ∧ ContinuousOn R (Ici 0) ∧
    ∀ t, 0 ≤ t →
      HasDerivWithinAt S (p.μ * (1 - S t) - p.β t * S t * I t) (Ici t) t ∧
      HasDerivWithinAt I (p.β t * S t * I t - (p.γ + p.μ) * I t) (Ici t) t ∧
      HasDerivWithinAt R (p.γ * I t - p.μ * R t) (Ici t) t

/-- For parameters in their ranges, the mean contact rate is positive.

Source: derived here. -/
theorem Params.meanContactRate_pos {p : Params} (hp : p.IsValid) : 0 < p.meanContactRate :=
  div_pos (intervalIntegral.intervalIntegral_pos_of_pos
    (hp.β_continuous.intervalIntegrable 0 p.T) hp.β_pos hp.T_pos) hp.T_pos

/-- For parameters in their ranges, `R₀ > 0`.

Source: derived here. -/
theorem Params.R₀_pos {p : Params} (hp : p.IsValid) : 0 < p.R₀ :=
  div_pos (Params.meanContactRate_pos hp) (add_pos hp.γ_pos hp.μ_pos)

/-- The disease-free state `(S, I, R) = (1, 0, 0)` is a solution for every parameter.

Source: derived here. -/
theorem Params.isSolution_diseaseFree (p : Params) :
    p.IsSolution (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
  refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, fun t _ => ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> simpa using hasDerivWithinAt_const _ _ _

end Domains.Biology.Epidemiology.SeasonallyForcedSIR
