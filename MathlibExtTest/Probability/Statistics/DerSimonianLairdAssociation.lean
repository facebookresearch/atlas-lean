/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.DerSimonianLairdAssociation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

namespace MathlibExtTest.Probability.Statistics.DerSimonianLairdAssociation

open MathlibExt.Probability.Statistics.MetaAnalysis MeasureTheory ProbabilityTheory
open WantedExt.Probability.Statistics.DerSimonianLairdWanted (dlEstimator equal_variances)

-- The mean is 2 and the sample variance is 2. Adding τ̂² = 1 halves the precision
-- from 2 to 1, giving a statistic of 4 rather than 8. The normal cutoff is |z| > 2.
example :
    dlAssociation (fun _ => 1) ![1, 3] le_rfl (fun _ => one_pos) =
      (4, gaussianReal 0 1 (Set.Iio (-2) ∪ Set.Ioi 2)) ∧
    (∑ i, inverseVarianceWeights (fun _ : Fin 2 => 1) i * (![1, 3] : Fin 2 → ℝ) i) ^ 2 *
      (∑ _ : Fin 2, (1 : ℝ)⁻¹) = 8 := by
  have hT : (dlAssociation (fun _ => 1) ![1, 3] le_rfl (fun _ => one_pos)).1 = 4 := by
    rw [dlAssociation_fst_fin_two]
    norm_num [max_def]
  refine ⟨Prod.ext hT ?_, ?_⟩
  · rw [dlAssociation_snd_eq_gaussianReal, hT]
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    have h : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [← h, sq_lt_sq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), lt_abs]
    constructor <;> rintro (hz | hz) <;> first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  · rw [sum_inverseVarianceWeights_mul]
    norm_num [Fin.sum_univ_two]

private theorem variances_pos (i : Fin 2) : 0 < (![1, 4] : Fin 2 → ℝ) i := by
  fin_cases i <;> norm_num

-- Independently, the equal-variance API gives sample variance 2 minus sampling variance 1.
example : dlEstimator (fun _ : Fin 2 => 1) ![1, 3] = 1 := by
  have h := (equal_variances (k := 2) le_rfl 1 one_pos ![1, 3] 0 le_rfl).1
  norm_num [Fin.sum_univ_two, max_def] at h
  exact h

-- With variances (1, 4), squared differences 25 and 1 exercise both truncation branches.
example : dlEstimator ![1, 4] ![1, -4] = 10 ∧ dlEstimator ![1, 4] ![0, 1] = 0 := by
  constructor <;> rw [dlEstimator_fin_two _ _ variances_pos] <;> norm_num [max_def]

-- The fixed-effect numerator is 1 - 4/4 = 0. With Q = 5 and scale 2/5, the extra
-- variance is 10. The new numerator is -15/77 and the total precision is 25/154.
-- The random-effects reference p-value is strictly below the fixed-effect value of 1.
example :
    (dlAssociation ![1, 4] ![1, -4] le_rfl variances_pos).1 = 18 / 77 ∧
    (∑ i, inverseVarianceWeights ![1, 4] i * (![1, -4] : Fin 2 → ℝ) i) ^ 2 *
      (∑ i, ((![1, 4] : Fin 2 → ℝ) i)⁻¹) = 0 ∧
    (dlAssociation ![1, 4] ![1, -4] le_rfl variances_pos).2 < 1 := by
  have hT : (dlAssociation ![1, 4] ![1, -4] le_rfl variances_pos).1 = 18 / 77 := by
    rw [dlAssociation_fst_fin_two]
    norm_num [max_def]
  refine ⟨hT, ?_, ?_⟩
  · rw [sum_inverseVarianceWeights_mul]
    norm_num [Fin.sum_univ_two]
  · rw [dlAssociation_snd_eq_gaussianReal, hT]
    let I := Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)
    have hI : 0 < gaussianReal 0 1 I := by
      refine pos_iff_ne_zero.mpr fun h => ?_
      have hvol := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
      norm_num [I, Real.volume_Ioo] at hvol
    have hsub : {z : ℝ | 18 / 77 < z ^ 2} ⊆ Iᶜ := by
      intro z hz hIz
      change (18 / 77 : ℝ) < z ^ 2 at hz
      have h₁ : -(1 / 4 : ℝ) < z := hIz.1
      have h₂ : z < (1 / 4 : ℝ) := hIz.2
      nlinarith [mul_pos (show 0 < z + 1 / 4 by linarith) (show 0 < 1 / 4 - z by linarith)]
    exact (measure_mono hsub).trans_lt (by
      simpa using prob_compl_lt_one_sub_of_lt_prob hI measurableSet_Ioo)

-- Three identical effects give Q = 0. Truncation keeps all three original weights
-- of 1/4, so the squared mean, 4, is multiplied by 3/4.
example : (dlAssociation (k := 3) (fun _ => 4) (fun _ => 2) (by decide)
    (fun _ => by norm_num)).1 = 3 := by
  have hτ := (equal_variances (k := 3) (by decide) 4 (by norm_num)
    (fun _ => 2) 0 le_rfl).1
  norm_num [Fin.sum_univ_succ, max_def] at hτ
  rw [dlAssociation_fst_eq, hτ]
  norm_num [Fin.sum_univ_succ]

-- At T* = 0, the strict reference event excludes just the normal's null singleton.
example : dlAssociation ![1, 4] ![0, 0] le_rfl variances_pos = (0, 1) := by
  have hT : (dlAssociation ![1, 4] ![0, 0] le_rfl variances_pos).1 = 0 := by
    rw [dlAssociation_fst_fin_two]
    norm_num
  refine Prod.ext hT ?_
  rw [dlAssociation_snd_eq_gaussianReal, hT]
  have hevent : {z : ℝ | 0 < z ^ 2} = ({0} : Set ℝ)ᶜ := by ext z; simp [sq_pos_iff]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [hevent, measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
    measure_univ, measure_singleton, tsub_zero]

-- A client may compare to fixed effects without computing either pooled mean.
example (y : Fin 4 → ℝ) : (dlAssociation (fun _ => 1) y (by decide) (fun _ => one_pos)).1 ≤
    (∑ i, inverseVarianceWeights (fun _ : Fin 4 => 1) i * y i) ^ 2 * 4 := by
  simpa using dlAssociation_fst_le_of_constant_variance (k := 4) (by decide) one_pos y

end MathlibExtTest.Probability.Statistics.DerSimonianLairdAssociation
