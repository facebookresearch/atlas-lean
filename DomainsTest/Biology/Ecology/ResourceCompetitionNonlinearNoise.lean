/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ResourceCompetitionNonlinearNoise
import Mathlib.Tactic.NormNum

/-!
# Tests for two species competing for one resource under nonlinear environmental noise

The parameters of Figure 1 of the preprint arXiv:1810.00954v2: `α₁ = 0.5`, `α₂ = 0.6`,
`β₁ = β₂ = 4`, `R̄ = 3`, `a₁ = a₂ = 1`, `b₁ = b₂ = 1`; the source's species `1` and `2` are the
indices `0` and `1` in Lean.

* The resource, the drift and the noise amplitude at the state with densities `(1, 2)`:
  `R = 3 - 1 - 2 = 0`, `f₁ = -1/2`, `f₂ = -3/5` and `g₁ = 2`.
* At the origin the invasion rates are `b R̄ - α`, that is `5/2` and `12/5`, and the noise vanishes.
* The invasion rate of species `2` on the invariant measure of species `1` alone is, with the
  factor `1/2` of the Itô correction, `Λ_{x₂} = 12/5 - (5/2)/(1 + 2) = 47/30`, and
  `Λ_{x₁} = 5/2 - (12/5)/(1 + 2) = 17/10`: the source prints `1.9` and `2.02`, which come from the
  denominators `b a + β` without the factor `1/2`; both rates are positive.
* The point mass at `(c, 0)`, `c > 0`, is carried by the axis of species `0`;
  `invasionRate_one_of_ae` gives the invasion rate of species `1` as `(b₁ R̄ - α₁) - b₁ a₀ c`, in
  the example `12/5 - 1 = 7/5`. The point mass at `(0, c)` gives `(b₀ R̄ - α₀) - b₀ a₁ c` for
  species `0`.
* With the factor `1/2` dropped, the example `a = b = β = 1`, `b₁ R̄ - α₁ = 1`, `b₂ R̄ - α₂ = 3/5`
  would give a positive rate `1/10`, whereas `crossInvasionRate` gives `3/5 - 2/3 < 0`.
-/

namespace DomainsTest.Biology.Ecology.ResourceCompetitionNonlinearNoise

open MeasureTheory
open Domains.Biology.Ecology.ResourceCompetitionNonlinearNoise
open scoped NNReal

/-- The parameters of Figure 1 of the source. -/
private noncomputable def figure1 : Params where
  Rbar := 3
  a := fun _ => 1
  b := fun _ => 1
  α := ![1 / 2, 3 / 5]
  β := fun _ => 4
  Rbar_pos := by norm_num
  a_pos := fun _ => by norm_num
  b_pos := fun _ => by norm_num
  α_nonneg := fun i => by fin_cases i <;> norm_num
  β_pos := fun _ => by norm_num

private noncomputable def state12 : State := ![1, 2]

example : figure1.resource state12 = 0 := by
  simp [Params.resource, figure1, state12, Fin.sum_univ_two]
  norm_num

example : figure1.f 0 state12 = -1 / 2 := by
  simp [Params.f, Params.resource, figure1, state12, Fin.sum_univ_two]
  norm_num

example : figure1.f 1 state12 = -3 / 5 := by
  simp [Params.f, Params.resource, figure1, state12, Fin.sum_univ_two]
  norm_num

example : figure1.g 0 state12 = 2 := by
  have : (4 : ℝ) * 1 = 2 ^ 2 := by norm_num
  simp [Params.g, figure1, state12, this]

example : figure1.invasionRate originMeasure 0 = 5 / 2 := by
  rw [Params.invasionRate_originMeasure]
  simp [figure1]
  norm_num

example : figure1.invasionRate originMeasure 1 = 12 / 5 := by
  rw [Params.invasionRate_originMeasure]
  simp [figure1]
  norm_num

example : figure1.crossInvasionRate 1 0 = 47 / 30 := by
  simp [Params.crossInvasionRate, figure1]
  norm_num

example : figure1.crossInvasionRate 0 1 = 17 / 10 := by
  simp [Params.crossInvasionRate, figure1]
  norm_num

/-- Parameters `a = b = β = 1` with the invariant measure of species `1` giving the rate
`3/5 - 2/3 < 0`. -/
private noncomputable def small : Params where
  Rbar := 1
  a := fun _ => 1
  b := fun _ => 1
  α := ![0, 2 / 5]
  β := fun _ => 1
  Rbar_pos := by norm_num
  a_pos := fun _ => by norm_num
  b_pos := fun _ => by norm_num
  α_nonneg := fun i => by fin_cases i <;> norm_num
  β_pos := fun _ => by norm_num

example : small.crossInvasionRate 1 0 < 0 := by
  simp [Params.crossInvasionRate, small]
  norm_num

/-- The point mass at the state with densities `(c, 0)`: species `0` present, species `1` absent. -/
private noncomputable def massOnAxisZero (c : ℝ≥0) : ProbabilityMeasure State :=
  ⟨Measure.dirac ![c, 0], inferInstance⟩

/-- The point mass at the state with densities `(0, c)`: species `1` present, species `0` absent. -/
private noncomputable def massOnAxisOne (c : ℝ≥0) : ProbabilityMeasure State :=
  ⟨Measure.dirac ![0, c], inferInstance⟩

/-- On the point mass at `(c, 0)` the invasion rate of species `1` is
`(b₁ R̄ - α₁) - b₁ a₀ c`. -/
private theorem massOnAxisZero_rate (p : Params) (c : ℝ≥0) :
    p.invasionRate (massOnAxisZero c) 1 = (p.b 1 * p.Rbar - p.α 1) - p.b 1 * p.a 0 * c := by
  have h1 : ∀ᵐ x ∂((massOnAxisZero c : ProbabilityMeasure State) : Measure State), x 1 = 0 := by
    change ∀ᵐ x ∂(Measure.dirac ![c, 0] : Measure State), x 1 = 0
    rw [ae_dirac_iff (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)]
    simp
  have hint : Integrable (fun x : State => (x 0 : ℝ))
      ((massOnAxisZero c : ProbabilityMeasure State) : Measure State) := by
    change Integrable (fun x : State => (x 0 : ℝ)) (Measure.dirac ![c, 0])
    exact integrable_dirac eNorm_lt_top
  rw [Params.invasionRate_one_of_ae p _ h1 hint]
  change _ - _ * _ * ∫ x, (x 0 : ℝ) ∂(Measure.dirac ![c, 0]) = _
  rw [integral_dirac]
  simp

/-- On the point mass at `(0, c)` the invasion rate of species `0` is
`(b₀ R̄ - α₀) - b₀ a₁ c`. -/
example (p : Params) (c : ℝ≥0) :
    p.invasionRate (massOnAxisOne c) 0 = (p.b 0 * p.Rbar - p.α 0) - p.b 0 * p.a 1 * c := by
  have h0 : ∀ᵐ x ∂((massOnAxisOne c : ProbabilityMeasure State) : Measure State), x 0 = 0 := by
    change ∀ᵐ x ∂(Measure.dirac ![0, c] : Measure State), x 0 = 0
    rw [ae_dirac_iff (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    simp
  have hint : Integrable (fun x : State => (x 1 : ℝ))
      ((massOnAxisOne c : ProbabilityMeasure State) : Measure State) := by
    change Integrable (fun x : State => (x 1 : ℝ)) (Measure.dirac ![0, c])
    exact integrable_dirac eNorm_lt_top
  rw [Params.invasionRate_zero_of_ae p _ h0 hint]
  change _ - _ * _ * ∫ x, (x 1 : ℝ) ∂(Measure.dirac ![0, c]) = _
  rw [integral_dirac]
  simp

/-- With the parameters of Figure 1 the point mass at `(1, 0)` gives species `1` the invasion rate
`12/5 - 1 = 7/5`. -/
example : figure1.invasionRate (massOnAxisZero 1) 1 = 7 / 5 := by
  rw [massOnAxisZero_rate]
  simp [figure1]
  norm_num

/-- The face of the origin: the origin is not on any species axis, and lies in the boundary. -/
example : origin ∈ boundary := by
  simp [origin, boundary]

example : origin ∉ speciesAxis 0 := by
  simp [origin, speciesAxis]

end DomainsTest.Biology.Ecology.ResourceCompetitionNonlinearNoise
