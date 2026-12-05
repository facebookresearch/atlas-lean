/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ReadDepthMixture

/-!
# Physical read-depth examples

The mixture examples pair a diploid normal column with a second integer copy column on two
intervals. Cell fractions are nonnegative and sum to one; interval weights are positive. Read and
histogram laws are evaluated only for positive mixed weighted totals, including zero-read samples.
An entirely zero table is used only to test that there is no column to normalize.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.ReadDepthMixture.Tests

open Convexity MeasureTheory ProbabilityTheory Finset

private def pair (a b : ℕ) (v : ℝ) (hv : 0 < v) : Profile 1 1 where
  copies j h := if h = 0 then 2 else if j = 0 then a else b
  weight j := if j = 0 then ⟨1, zero_lt_one⟩ else ⟨v, hv⟩

private def half : StdSimplex ℝ (Fin 2) := StdSimplex.ofWeights (fun _ => 1 / 2)
  (fun _ => by norm_num) (by norm_num [Fin.sum_univ_succ])

private abbrev equalWeight := pair 1 0 1 (by norm_num)
private abbrev unequalWeight := pair 1 0 2 (by norm_num)

private theorem equalTotal : 0 < equalWeight.total half := by
  norm_num [Profile.total, Profile.columnTotal, equalWeight, pair, half, Fin.sum_univ_succ]

private theorem unequalTotal : 0 < unequalWeight.total half := by
  norm_num [Profile.total, Profile.columnTotal, unequalWeight, pair, half, Fin.sum_univ_succ]

private theorem equalFirst : equalWeight.intervalProb half equalTotal 0 = 3 / 5 := by
  rw [Profile.intervalProb_eq]
  norm_num [Profile.total, Profile.columnTotal, equalWeight, pair, half, Fin.sum_univ_succ]

example : equalWeight.intervalProb half equalTotal 1 = 2 / 5 := by
  rw [Profile.intervalProb_eq]
  norm_num [Profile.total, Profile.columnTotal, equalWeight, pair, half, Fin.sum_univ_succ]

-- For these two equal cell fractions, unit interval weights and columns (2,2) and (1,0),
-- averaging normalized columns gives 3/4 for the first interval, not its read probability.
example : equalWeight.intervalProb half equalTotal 0 ≠ 3 / 4 := by rw [equalFirst]; norm_num

example : ((equalWeight.atomLaw half equalTotal).map Sigma.fst) 0 = ENNReal.ofReal (4 / 5) := by
  rw [Profile.atomLaw_map_fst_apply]
  norm_num [Profile.total, Profile.columnTotal, equalWeight, pair, half, Fin.sum_univ_succ]

example : unequalWeight.intervalProb half unequalTotal 0 = 3 / 7 ∧
    unequalWeight.intervalProb half unequalTotal 1 = 4 / 7 := by
  constructor <;> rw [Profile.intervalProb_eq] <;>
    norm_num [Profile.total, Profile.columnTotal, unequalWeight, pair, half, Fin.sum_univ_succ]

private abbrev deleted := pair 0 0 1 (by norm_num)
private def tumorOnly : StdSimplex ℝ (Fin 2) := StdSimplex.ofWeights
  (fun i => if i = 0 then 0 else 1) (fun i => by split <;> norm_num)
  (by norm_num [Fin.sum_univ_succ])

example : ¬ 0 < deleted.total tumorOnly := by
  norm_num [Profile.total, Profile.columnTotal, deleted, pair, tumorOnly, Fin.sum_univ_succ]

private theorem deletedTotal : 0 < deleted.total half := by
  norm_num [Profile.total, Profile.columnTotal, deleted, pair, half, Fin.sum_univ_succ]

example : ((deleted.atomLaw half deletedTotal).map Sigma.fst) 1 = 0 := by
  rw [Profile.atomLaw_map_fst_apply]
  norm_num [Profile.columnTotal, deleted, pair, Fin.sum_univ_succ]

example : deleted.intervalProb half deletedTotal 1 = 1 / 2 := by
  rw [Profile.intervalProb_eq]
  norm_num [Profile.total, Profile.columnTotal, deleted, pair, half, Fin.sum_univ_succ]

private theorem flatTotal (k : ℕ) : 0 < (pair k k 1 (by norm_num)).total half := by
  simp [Profile.total, Profile.columnTotal, pair, half, Fin.sum_univ_succ]
  positivity

-- Here both columns have the same interval composition: (2,2) versus (2,2) or (4,4).
-- With unit weights and equal cell fractions, the two profiles give the same iid count law at N.
example (N : ℕ) : (pair 2 2 1 (by norm_num)).countLaw half (flatTotal 2) N =
    (pair 4 4 1 (by norm_num)).countLaw half (flatTotal 4) N := by
  apply Profile.countLaw_eq_of_intervalProb_eq
  funext j
  fin_cases j <;> simp [Profile.intervalProb_eq, Profile.total, Profile.columnTotal,
    pair, half, Fin.sum_univ_succ] <;> norm_num

example : equalWeight.countLaw half equalTotal 0 = Measure.dirac 0 :=
  equalWeight.countLaw_zero half equalTotal

example : (equalWeight.countLaw half equalTotal 2).real {fun _ => 1} = 12 / 25 := by
  rw [Profile.countLaw_real_singleton, multinomialReal_eq_factorial_div (by simp)]
  rw [Fin.prod_univ_two, Fin.prod_univ_two, equalFirst, Profile.intervalProb_eq]
  norm_num [Profile.total, Profile.columnTotal, equalWeight, pair, half, Fin.sum_univ_succ]

private theorem tumorTotal : 0 < equalWeight.total tumorOnly := by
  norm_num [Profile.total, Profile.columnTotal, equalWeight, pair, tumorOnly, Fin.sum_univ_succ]

-- With unit interval weights, columns (2,2) and (1,0), and cell fractions (0,1), the second
-- interval has zero read probability, even though the unoccupied normal genome contains it.
example : (equalWeight.countLaw tumorOnly tumorTotal 1).real
    {fun j => if j = 0 then 0 else 1} = 0 := by
  rw [Profile.countLaw_real_singleton]
  norm_num [multinomialReal, Profile.intervalProb_eq, Profile.total, Profile.columnTotal,
    equalWeight, pair, tumorOnly, Fin.sum_univ_succ, Fin.prod_univ_succ]

-- The physical word uses one copy from the normal column and one from the aberrant column.
example : equalWeight.histogram (fun i : Fin 2 => if i = 0 then
    ⟨0, 1, ⟨1, by decide⟩⟩ else ⟨1, 0, ⟨0, by decide⟩⟩) = fun _ => 1 := by
  funext j
  fin_cases j <;> decide

private def noCopies : Profile 1 0 where
  copies _ _ := 0
  weight _ := ⟨1, by norm_num⟩

example : (Set.range noCopies.normalizedColumn) = ∅ := by
  ext p
  constructor
  · rintro ⟨h, rfl⟩
    have hp := h.property
    simp [Profile.columnTotal, noCopies] at hp
  · simp

private def singleInterval : Profile 0 0 where
  copies _ _ := 2
  weight _ := ⟨3, by norm_num⟩

example (η : StdSimplex ℝ (Fin 1)) : ∃ hT : 0 < singleInterval.total η,
    singleInterval.intervalProb η hT 0 = 1 := by
  have h : 0 < singleInterval.total η := by
    norm_num [Profile.total, Profile.columnTotal, singleInterval, η.weights_apply_eq_one]
  exact ⟨h, by simpa using singleInterval.sum_intervalProb η h⟩

-- The weighted normalization on input copy amounts is not homogeneous of degree one.
example : weightAndNormalize (fun _ : Fin 1 => 2) (2 • (fun _ => (1 : ℝ))) ≠
    2 • weightAndNormalize (fun _ : Fin 1 => 2) (fun _ => (1 : ℝ)) := by
  intro e
  have h := congrFun e 0
  norm_num [weightAndNormalize] at h

end Domains.Biology.CancerGenomics.ReadDepthMixture.Tests
