/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GroupRelativeAdvantage

/-!
# Group-relative advantage tests

* The group of rewards `1, 0` has mean `1/2` and empirical variance `1/4` with divisor `G = 2`.
  With `ε = 3/4` the normalizer is `√(1/4 + 3/4) = 1` and the estimates are `1/2` and `-1/2`; with
  `ε = 0` they are `1` and `-1`. With the divisor `G - 1 = 1` the variance is `1/2` and the
  estimate of the first response for `ε = 0` is `√(1/2)`, the factor `√((G - 1) / G)`.
* A group of equal rewards has empirical variance `0`, and its estimates are `0` for every `ε`,
  `ε = 0` included.
* Under a Dirac measure at `y₀` the population advantage is `(r x y - r x y₀) / √ε`.
* Under the fair coin on `Bool`, the empirical distribution of the group `true, false`, the reward
  `1` on `true` and `0` on `false` has population advantage `1/2` at `true` for `ε = 3/4`.
-/

@[expose] public section

namespace Cslib.MachineLearning.GroupRelativeAdvantageTests

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Probability.FiniteProbability (sampleMean sampleVar sampleVarUnbiased)
open Cslib.MachineLearning.GroupRelativeAdvantage

/-- The rewards `1, 0` of a group of two responses. -/
noncomputable def r₂ : Fin 2 → ℝ := ![1, 0]

lemma sampleMean_r₂ : sampleMean r₂ = 1 / 2 := by
  simp [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, r₂]

lemma sampleVar_r₂ : sampleVar r₂ = 1 / 4 := by
  simp only [MathlibExt.Probability.FiniteProbability.sampleVar, sampleMean_r₂]
  simp [r₂]
  norm_num

example : sampleVarUnbiased r₂ = 1 / 2 := by
  simp only [MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div, sampleMean_r₂]
  simp [r₂]
  norm_num

lemma sqrt_quarter : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

example : groupAdvantage r₂ (3 / 4) 0 = 1 / 2 := by
  rw [groupAdvantage, sampleMean_r₂, sampleVar_r₂]
  norm_num [r₂]

example : groupAdvantage r₂ (3 / 4) 1 = -1 / 2 := by
  rw [groupAdvantage, sampleMean_r₂, sampleVar_r₂]
  norm_num [r₂]

lemma groupAdvantage_r₂_zero : groupAdvantage r₂ 0 0 = 1 := by
  rw [groupAdvantage, sampleMean_r₂, sampleVar_r₂, add_zero, sqrt_quarter]
  norm_num [r₂]

example : groupAdvantage r₂ 0 1 = -1 := by
  rw [groupAdvantage, sampleMean_r₂, sampleVar_r₂, add_zero, sqrt_quarter]
  norm_num [r₂]

example (ε : ℝ) : groupAdvantage r₂ ε 0 + groupAdvantage r₂ ε 1 = 0 := by
  simpa [Fin.sum_univ_two] using sum_groupAdvantage r₂ ε

-- With the divisor `G - 1`, the estimate for `ε = 0` is `√((G - 1) / G) = √(1 / 2)` times `1`.
example : (r₂ 0 - sampleMean r₂) / √(sampleVarUnbiased r₂) = √(1 / 2) := by
  rw [sub_div_sqrt_sampleVarUnbiased_eq_mul_groupAdvantage_zero r₂ (by rw [sampleVar_r₂]; norm_num),
    groupAdvantage_r₂_zero]
  norm_num

-- A group of equal rewards has empirical variance `0` and estimates `0`, also for `ε = 0`.
example (c : ℝ) : sampleVar (fun _ : Fin 3 => c) = 0 :=
  sampleVar_eq_zero_iff.mpr fun _ _ => rfl

example (c ε : ℝ) (i : Fin 3) : groupAdvantage (fun _ : Fin 3 => c) ε i = 0 :=
  groupAdvantage_eq_zero_of_sampleVar_eq_zero (sampleVar_eq_zero_iff.mpr fun _ _ => rfl) ε i

-- A group with two different rewards has positive empirical variance.
example : sampleVar r₂ ≠ 0 := fun h => by
  have := sampleVar_eq_zero_iff.mp h 0 1
  norm_num [r₂] at this

-- Under a Dirac measure the mean is the reward of its atom and the variance is `0`.
example {X Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] (r : X → Y → ℝ) (ε : ℝ)
    (x : X) (y₀ y : Y) :
    populationAdvantage (fun _ => Measure.dirac y₀) r ε x y = (r x y - r x y₀) / √ε := by
  rw [populationAdvantage_def, integral_dirac, variance_dirac, zero_add]

-- The fair coin on `Bool`, as the empirical distribution of the group `true, false`: the reward
-- `1` on `true` has mean `1/2` and variance `1/4`, so for `ε = 3/4` the advantage of `true` is
-- `1/2`.
example (x : Unit) :
    populationAdvantage (fun _ => ∑ j : Bool, (Fintype.card Bool : ℝ≥0∞)⁻¹ • Measure.dirac j)
      (fun _ b => if b then 1 else 0) (3 / 4) x true = 1 / 2 := by
  have h := groupAdvantage_eq_populationAdvantage_empirical
    (fun (_ : Unit) (b : Bool) => if b then (1 : ℝ) else 0) (3 / 4) x (measurable_of_finite _)
    (fun j : Bool => j) true
  rw [← h]
  have hmean : sampleMean (fun j : Bool => if j then (1 : ℝ) else 0) = 1 / 2 := by
    simp [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div]
  have hvar : sampleVar (fun j : Bool => if j then (1 : ℝ) else 0) = 1 / 4 := by
    simp only [MathlibExt.Probability.FiniteProbability.sampleVar, hmean]
    simp
    norm_num
  rw [groupAdvantage, hmean, hvar]
  norm_num

end Cslib.MachineLearning.GroupRelativeAdvantageTests
