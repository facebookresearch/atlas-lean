/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.WeightedMedianMRConsistency
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the consistency of the weighted median MR estimator

* Five variants with equal weights `1/5`, four of them valid with ratio estimate `0` and the fifth
  with the diverging ratio estimate `N`: the valid weight `4/5` exceeds the margin `3/5`, and the
  estimator converges in measure to `0`.
* Two variants with weights `3/5` (valid, ratio estimate `0`) and `2/5` (ratio estimate `1`): the
  valid weight is a strict majority but below the margin `4/5`, and the estimator is `2/5` at every
  sample size, so it does not converge to `0`.
* Three variants, none with more than half of the weight, as Bowden, Davey Smith, Haycock and
  Burgess (2016) assume: two valid ones with ratio estimate `0` and weights `1/4` and `3/10`, and
  an invalid one with ratio estimate `1` and weight `9/20`. The valid weight `11/20` is more than
  half but below the margin `29/40`, and the estimator is `4/15` or `3/14` at every sample size,
  as the order puts the tied valid estimate of weight `1/4` or that of weight `3/10` first, so it
  does not converge to `0` either way.
-/

namespace DomainsTest.Biology.StatisticalGenetics.WeightedMedianMRConsistency

open MeasureTheory Filter
open scoped Topology
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate)
open WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted
open WantedExt.Biology.StatisticalGenetics.WeightedMedianMRConsistencyWanted

-- A sequence equal to its limit converges in measure.
private theorem tendstoInMeasure_const (c : ℝ) :
    TendstoInMeasure (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => c) atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  simp [not_le.2 hε]

-- The ratio estimates `0, 0, 0, 0, N` of the five-variant example are increasing.
private theorem monotone_five (N : ℕ) : Monotone fun j : Fin 5 =>
    ratioEstimate (fun _ : Fin 5 => (1 : ℝ)) (fun k : Fin 5 => if k = 4 then (N : ℝ) else 0)
      ((Equiv.refl (Fin 5)) j) := by
  intro i j hij
  revert hij
  fin_cases i <;> fin_cases j <;> simp [ratioEstimate]

-- The four valid ratio estimates are constant, equal to `0`.
private theorem valid_five (N : ℕ) (j : Fin 5) (hj : j ∈ ({0, 1, 2, 3} : Finset (Fin 5))) :
    ratioEstimate (fun _ : Fin 5 => (1 : ℝ)) (fun k : Fin 5 => if k = 4 then (N : ℝ) else 0) j =
      0 := by
  have hj4 : j ≠ 4 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> decide
  simp [ratioEstimate, hj4]

-- Five variants, the fifth invalid with the diverging ratio estimate `N`.
example : TendstoInMeasure (Measure.dirac ())
    (fun (N : ℕ) (_ : Unit) => weightedMedianMREstimator (fun _ : Fin 5 => (1 : ℝ))
      (fun k : Fin 5 => if k = 4 then (N : ℝ) else 0) (fun _ => 1 / 5) (Equiv.refl _))
    atTop (fun _ => 0) := by
  have hsum : ∑ _j : Fin 5, (1 / 5 : ℝ) = 1 := by
    simp
  have hvalid : (1 + 1 / 5) / 2 < ∑ _j ∈ ({0, 1, 2, 3} : Finset (Fin 5)), (1 / 5 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, (by decide : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4)]
    norm_num
  have hconv : ∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)), TendstoInMeasure (Measure.dirac ())
      (fun (N : ℕ) (_ : Unit) => ratioEstimate (fun _ : Fin 5 => (1 : ℝ))
        (fun k : Fin 5 => if k = 4 then (N : ℝ) else 0) j) atTop (fun _ => 0) := by
    intro j hj
    have h : (fun (N : ℕ) (_ : Unit) => ratioEstimate (fun _ : Fin 5 => (1 : ℝ))
        (fun k : Fin 5 => if k = 4 then (N : ℝ) else 0) j) = fun _ _ => 0 := by
      funext N _
      exact valid_five N j hj
    rw [h]
    exact tendstoInMeasure_const 0
  exact tendstoInMeasure_weightedMedianMREstimator {0, 1, 2, 3} 0 (fun _ _ _ => 1)
    (fun N k _ => if k = 4 then (N : ℝ) else 0) (fun _ _ _ => 1 / 5)
    (fun _ _ => Equiv.refl _) (fun _ => 1 / 5)
    (fun _ _ => ae_of_all _ fun _ => one_ne_zero)
    (fun _ _ => ae_of_all _ fun _ => by norm_num)
    (fun _ => ae_of_all _ fun _ => hsum)
    (fun N _ => monotone_five N) (fun _ => by norm_num) hsum
    (fun _ => tendstoInMeasure_const _) hconv 0 (fun _ => le_rfl) hvalid

-- Two variants with weights `3/5` and `2/5` and ratio estimates `0` and `1`.
private theorem two_variants :
    weightedMedianMREstimator (fun _ : Fin 2 => (1 : ℝ)) ![0, 1] ![3 / 5, 2 / 5]
      (Equiv.refl _) = 2 / 5 := by
  have h0 : Finset.Iic (0 : Fin 2) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 2) = {0, 1} := by decide
  simp only [weightedMedianMREstimator, weightedMedianInterpolant, midpointPercentile,
    cumulativeWeight, ratioEstimate, Equiv.refl_apply, Fin.sum_univ_one, Fin.succ_zero_eq_one,
    Fin.castSucc_zero, h0, h1, Finset.sum_singleton]
  rw [Finset.sum_pair (by decide)]
  norm_num

-- A strict valid-weight majority without the margin: the estimator stays at `2/5`.
example : (1 / 2 : ℝ) < 3 / 5 ∧ ¬ ((1 + 3 / 5) / 2 < (3 / 5 : ℝ)) ∧
    ¬ TendstoInMeasure (Measure.dirac ())
      (fun (_ : ℕ) (_ : Unit) => weightedMedianMREstimator (fun _ : Fin 2 => (1 : ℝ)) ![0, 1]
        ![3 / 5, 2 / 5] (Equiv.refl _)) atTop (fun _ => 0) := by
  refine ⟨by norm_num, by norm_num, fun h => ?_⟩
  have h' := tendstoInMeasure_iff_dist.1 h (1 / 5) (by norm_num)
  simp only [two_variants] at h'
  have hset : {x : Unit | (1 / 5 : ℝ) ≤ dist (2 / 5 : ℝ) 0} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Real.dist_eq]
    norm_num [abs_of_pos]
  rw [hset, measure_univ] at h'
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')

-- A sequence constantly equal to a nonzero value does not converge in measure to `0`.
private theorem not_tendstoInMeasure_const {c : ℝ} (hc : c ≠ 0) :
    ¬ TendstoInMeasure (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => c) atTop (fun _ => 0) := by
  intro h
  have h' := tendstoInMeasure_iff_dist.1 h |c| (abs_pos.2 hc)
  have hset : {x : Unit | |c| ≤ dist c 0} = Set.univ := by
    ext x
    simp
  rw [hset, measure_univ] at h'
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')

-- Three variants with ratio estimates `0, 0, 1` and weights `1/4, 3/10, 9/20`, in their order.
private theorem three_variants :
    weightedMedianMREstimator (fun _ : Fin 3 => (1 : ℝ)) ![0, 0, 1] ![1 / 4, 3 / 10, 9 / 20]
      (Equiv.refl _) = 4 / 15 := by
  have h0 : Finset.Iic (0 : Fin 3) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
  have h2 : Finset.Iic (2 : Fin 3) = {0, 1, 2} := by decide
  simp [weightedMedianMREstimator, weightedMedianInterpolant, midpointPercentile,
    cumulativeWeight, ratioEstimate, Fin.sum_univ_two, h0, h1, h2]
  norm_num

-- The same variants, with the two tied valid estimates in the other order.
private theorem three_variants_swap :
    weightedMedianMREstimator (fun _ : Fin 3 => (1 : ℝ)) ![0, 0, 1] ![1 / 4, 3 / 10, 9 / 20]
      (Equiv.swap 0 1) = 3 / 14 := by
  have h0 : Finset.Iic (0 : Fin 3) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
  have h2 : Finset.Iic (2 : Fin 3) = {0, 1, 2} := by decide
  simp [weightedMedianMREstimator, weightedMedianInterpolant, midpointPercentile,
    cumulativeWeight, ratioEstimate, Fin.sum_univ_two, h0, h1, h2, Equiv.swap_apply_of_ne_of_ne]
  norm_num

-- No variant carries more than half of the weight and the valid ones carry more than half, but
-- the margin fails; in either order of the tied valid estimates the estimator stays away from `0`.
example : (∀ j, (![1 / 4, 3 / 10, 9 / 20] : Fin 3 → ℝ) j < 1 / 2) ∧
    (1 / 2 : ℝ) < 1 / 4 + 3 / 10 ∧ ¬ ((1 + 9 / 20) / 2 < (1 / 4 + 3 / 10 : ℝ)) ∧
    Monotone (fun j => ratioEstimate (fun _ : Fin 3 => (1 : ℝ)) ![0, 0, 1] (Equiv.refl _ j)) ∧
    Monotone (fun j => ratioEstimate (fun _ : Fin 3 => (1 : ℝ)) ![0, 0, 1] (Equiv.swap 0 1 j)) ∧
    ¬ TendstoInMeasure (Measure.dirac ())
      (fun (_ : ℕ) (_ : Unit) => weightedMedianMREstimator (fun _ : Fin 3 => (1 : ℝ)) ![0, 0, 1]
        ![1 / 4, 3 / 10, 9 / 20] (Equiv.refl _)) atTop (fun _ => 0) ∧
    ¬ TendstoInMeasure (Measure.dirac ())
      (fun (_ : ℕ) (_ : Unit) => weightedMedianMREstimator (fun _ : Fin 3 => (1 : ℝ)) ![0, 0, 1]
        ![1 / 4, 3 / 10, 9 / 20] (Equiv.swap 0 1)) atTop (fun _ => 0) := by
  refine ⟨fun j => by fin_cases j <;> norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    revert hij
    fin_cases i <;> fin_cases j <;> simp [ratioEstimate]
  · intro i j hij
    revert hij
    fin_cases i <;> fin_cases j <;> simp [ratioEstimate, Equiv.swap_apply_of_ne_of_ne]
  · rw [three_variants]
    exact not_tendstoInMeasure_const (by norm_num)
  · rw [three_variants_swap]
    exact not_tendstoInMeasure_const (by norm_num)

end DomainsTest.Biology.StatisticalGenetics.WeightedMedianMRConsistency
