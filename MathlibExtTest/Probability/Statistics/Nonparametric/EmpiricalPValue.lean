/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Nonparametric.EmpiricalPValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for empirical p-values against i.i.d. null scores

* `empiricalPValue` is evaluated by unfolding on concrete scores: ties count as at least the
  observed score, the count is shifted by one and divided by one plus the number of null scores,
  and the upper-tail and lower-tail orientations give different values.
* `measure_rankCount_lt_eq` is applied to three i.i.d. uniform coordinates, and the conclusion
  fails for three i.i.d. coordinates with the atomic law `dirac 0`.
* `abs_measureReal_empiricalPValue_le_sub_le` and its lower-tail version are applied to a
  concrete family in which the replaced null score depends on the observed score.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.Statistics.SplitConformalExactCoverage

namespace MathlibExtTest.Probability.Statistics.Nonparametric.EmpiricalPValue

/-- The uniform law on `[0, 1]`, a probability measure with no atoms. -/
noncomputable abbrev unifIcc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unifIcc := ⟨by simp [unifIcc]⟩

theorem unifIcc_singleton (x : ℝ) : unifIcc {x} = 0 := by
  simp [unifIcc]

/-! ### The empirical p-value on concrete scores -/

/-- Observed score `2` against null scores `(1, 3, 2)`: the scores `3` and `2` are at least `2`
(the tie counts), so the p-value is `(1 + 2) / (3 + 1)`. -/
example : empiricalPValue 2 ![(1 : ℝ), 3, 2] = 3 / 4 := by
  simp only [empiricalPValue, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fintype.card_fin]
  norm_num

/-- A strict count, a count without the added one, or a denominator without the added one would
give `1 / 2`, `1 / 2` or `1`, not the empirical p-value `3 / 4`. -/
example : empiricalPValue 2 ![(1 : ℝ), 3, 2] ≠ 1 / 2 ∧ empiricalPValue 2 ![(1 : ℝ), 3, 2] ≠ 1 := by
  simp only [empiricalPValue, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fintype.card_fin]
  norm_num

/-- An observed score larger than every null score has p-value `1 / (3 + 1)`, not `0`. -/
example : empiricalPValue 5 ![(1 : ℝ), 3, 2] = 1 / 4 := by
  simp only [empiricalPValue, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fintype.card_fin]
  norm_num

/-- An observed score smaller than every null score has p-value `1`. -/
example : empiricalPValue 0 ![(1 : ℝ), 3, 2] = 1 := by
  simp only [empiricalPValue, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fintype.card_fin]
  norm_num

/-- The two orientations differ at the observed score `3`: one null score is at least `3`, so the
upper-tail p-value is `2 / 4`, while all three are at most `3`, so the lower-tail p-value
`empiricalPValue (-3) (-d)` is `4 / 4`. -/
example : empiricalPValue 3 ![(1 : ℝ), 3, 2] = 1 / 2 ∧
    empiricalPValue (-3) (fun h => -![(1 : ℝ), 3, 2] h) = 1 := by
  simp only [empiricalPValue, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fintype.card_fin]
  norm_num

/-- With no null scores the empirical p-value is `1 / (0 + 1) = 1`. -/
example (t : ℝ) : empiricalPValue t (Fin.elim0 : Fin 0 → ℝ) = 1 := by
  simp [empiricalPValue]

/-! ### Uniform rank counts -/

/-- Coordinates of a product of uniform laws are independent. -/
theorem iIndepFun_coord (n : ℕ) :
    iIndepFun (fun j (x : Fin n → ℝ) => x j) (Measure.pi fun _ : Fin n => unifIcc) :=
  iIndepFun_pi (X := fun _ (y : ℝ) => y) fun _ => aemeasurable_id

/-- Each coordinate of a product of uniform laws has the uniform law. -/
theorem hasLaw_coord (n : ℕ) (j : Fin n) :
    HasLaw (fun x : Fin n → ℝ => x j) unifIcc (Measure.pi fun _ : Fin n => unifIcc) :=
  ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩

/-- For three i.i.d. uniform coordinates, fewer than two coordinates are strictly smaller than
the middle coordinate with probability `2 / 3`. -/
example : (Measure.pi fun _ : Fin 3 => unifIcc) {x | rankCount x 1 < 2} = 2 / 3 := by
  have h := measure_rankCount_lt_eq (iIndepFun_coord 3) unifIcc (hasLaw_coord 3)
    unifIcc_singleton 1 (k := 2) (by norm_num)
  simpa using h

/-- Coordinates of a product of Dirac laws at `0` are independent, each with law `dirac 0`, an
atom of mass `1` at `0`. -/
theorem dirac_coord_hypotheses :
    iIndepFun (fun j (x : Fin 3 → ℝ) => x j) (Measure.pi fun _ : Fin 3 => Measure.dirac (0 : ℝ)) ∧
      (∀ j, HasLaw (fun x : Fin 3 → ℝ => x j) (Measure.dirac 0)
        (Measure.pi fun _ : Fin 3 => Measure.dirac (0 : ℝ))) ∧
      Measure.dirac (0 : ℝ) {0} = 1 :=
  ⟨iIndepFun_pi (X := fun _ (y : ℝ) => y) fun _ => aemeasurable_id,
    fun j => ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩,
    Measure.dirac_apply_of_mem rfl⟩

/-- For three i.i.d. coordinates with the atomic law `dirac 0` (`dirac_coord_hypotheses`), all
coordinates tie, so almost surely no coordinate is strictly smaller than the first one: the
probability is `1`, not `1 / 3`. Only the absence of atoms fails among the hypotheses of
`measure_rankCount_lt_eq`. -/
example : (Measure.pi fun _ : Fin 3 => Measure.dirac (0 : ℝ)) {x | rankCount x 0 < 1} = 1 ∧
    (1 : ENNReal) ≠ 1 / 3 := by
  refine ⟨le_antisymm prob_le_one ?_, ?_⟩
  swap
  · intro h
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_one, ENNReal.toReal_div] at h2
    norm_num at h2
  have hsub : Set.univ.pi (fun _ : Fin 3 => ({0} : Set ℝ)) ⊆ {x | rankCount x 0 < 1} := by
    intro x hx
    have hx0 : ∀ j, x j = 0 := fun j => by simpa using hx j (Set.mem_univ j)
    simp [rankCount, hx0]
  calc (1 : ENNReal) = (Measure.pi fun _ : Fin 3 => Measure.dirac (0 : ℝ))
        (Set.univ.pi fun _ => ({0} : Set ℝ)) := by
        rw [Measure.pi_pi]
        simp
    _ ≤ _ := measure_mono hsub

/-! ### The empirical p-value with one dependent null score -/

/-- Null scores on three uniform coordinates: `D 0 = T + 1` depends on the observed score
`T = x 0`, and `D 1`, `D 2` are the other coordinates. -/
noncomputable def nullScores : Fin 3 → (Fin 3 → ℝ) → ℝ :=
  fun h x => if h = 0 then x 0 + 1 else x h

theorem update_nullScores :
    Function.update nullScores 0 (fun x => x 0) = fun j (x : Fin 3 → ℝ) => x j := by
  funext j x
  by_cases hj : j = 0
  · subst hj
    simp
  · simp [nullScores, hj]

/-- The definition of `nullScores` is not the coordinate family: `D 0 = x 0 + 1`. -/
example (x : Fin 3 → ℝ) : nullScores 0 x = x 0 + 1 ∧ nullScores 2 x = x 2 := by
  simp [nullScores]

/-- With the dependent null score `D 0 = T + 1`, the empirical p-value of `T = x 0` is within
`2 / 3` of uniform at level `1 / 2`. -/
example :
    |(Measure.pi fun _ : Fin 3 => unifIcc).real
        {x | empiricalPValue (x 0) (fun h => nullScores h x) ≤ 1 / 2} - 1 / 2| ≤ 2 / 3 := by
  have h := abs_measureReal_empiricalPValue_le_sub_le (T := fun x : Fin 3 → ℝ => x 0)
    (D := nullScores) 0 (by rw [update_nullScores]; exact iIndepFun_coord 3) unifIcc
    (by rw [update_nullScores]; exact hasLaw_coord 3) unifIcc_singleton
    (u := 1 / 2) (by norm_num) (by norm_num)
  simpa using h

/-- The lower-tail version for the same family, at level `1 / 4`. -/
example :
    |(Measure.pi fun _ : Fin 3 => unifIcc).real
        {x | empiricalPValue (-x 0) (fun h => -nullScores h x) ≤ 1 / 4} - 1 / 4| ≤ 2 / 3 := by
  have h := abs_measureReal_empiricalPValue_neg_le_sub_le (T := fun x : Fin 3 → ℝ => x 0)
    (D := nullScores) 0 (by rw [update_nullScores]; exact iIndepFun_coord 3) unifIcc
    (by rw [update_nullScores]; exact hasLaw_coord 3) unifIcc_singleton
    (u := 1 / 4) (by norm_num) (by norm_num)
  simpa using h

end MathlibExtTest.Probability.Statistics.Nonparametric.EmpiricalPValue
