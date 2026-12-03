/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ParetoBetaSpectrum
import Mathlib.Tactic.NormNum

/-! # Checks of the Pareto–Beta spectrum likelihood and fitting formulas -/

noncomputable section

namespace Domains.Biology.CancerGenomics.ParetoBetaSpectrum.Tests

open ProbabilityTheory
open scoped ENNReal unitInterval

private def weights : PMF (Option (Fin 2)) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (match j with
    | none => 1 / 4 | some i => if i = 0 then 1 / 4 else 1 / 2)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · norm_num [Fintype.sum_option, Fin.sum_univ_succ]
      · rintro (_ | i) _
        · norm_num
        · change 0 ≤ if i = 0 then (1 : ℝ) / 4 else 1 / 2
          split <;> norm_num)

-- Pareto(scale = 1/2, shape = 1), Beta(1,1), Beta(2,1), with weights 1/4, 1/4, 1/2.
private def mixed : Model 2 where
  scale := ⟨1 / 2, by norm_num⟩
  shape := ⟨1, by norm_num⟩
  a j := if j = 0 then ⟨1, by norm_num⟩ else ⟨2, by norm_num⟩
  b _ := ⟨1, by norm_num⟩
  weight := weights

private def quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩
private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem beta11 : beta 1 1 = 1 := by norm_num [beta, Real.Gamma_nat_eq_factorial]
private theorem beta21 : beta 2 1 = 1 / 2 := by norm_num [beta, Real.Gamma_nat_eq_factorial]

-- The Pareto part vanishes here; both Betas, including the last indexed component, remain.
private theorem belowCutoff : mixed.density quarter = ENNReal.ofReal (1 / 2) := by
  norm_num [Model.density_eq, mixed, weights, quarter, closedBetaPDF, paretoPDF, paretoPDFReal,
    betaPDF, betaPDFReal, beta11, beta21, Fin.sum_univ_succ, ← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add]

-- At the cutoff the Pareto contributes 1/2; replacing ≥ by > would give 3/4, not 5/4.
private theorem atCutoff : mixed.density half = ENNReal.ofReal (5 / 4) := by
  norm_num [Model.density_eq, mixed, weights, half, closedBetaPDF, paretoPDF, paretoPDFReal,
    betaPDF, betaPDFReal, beta11, beta21, Fin.sum_univ_succ, ← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add, Real.rpow_neg (by norm_num : 0 ≤ (1 : ℝ) / 2), Real.rpow_two]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

-- Above one only the untruncated Pareto remains; at one the Beta endpoint values matter.
example : mixed.density 2 = ENNReal.ofReal (1 / 32) := by
  norm_num [Model.density_eq, mixed, weights, closedBetaPDF, paretoPDF, paretoPDFReal,
    betaPDF, betaPDFReal, Fin.sum_univ_succ, ← ENNReal.ofReal_mul,
    Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_two]

example : mixed.density 1 = ENNReal.ofReal (11 / 8) := by
  norm_num [Model.density_eq, mixed, weights, closedBetaPDF, paretoPDF, paretoPDFReal,
    beta11, beta21, Fin.sum_univ_succ, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num : 0 ≤ (1 : ℝ) / 4) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

public theorem singular_left_endpoint : closedBetaPDF (1 / 2) 1 0 = ∞ := by
  have hn : 0 < ENNReal.ofReal (1 / beta (1 / 2) 1) :=
    ENNReal.ofReal_pos.mpr (one_div_pos.mpr (beta_pos (by norm_num) (by norm_num)))
  rw [closedBetaPDF, ite_eq_left rfl, ENNReal.zero_rpow_of_neg (by norm_num : (1 : ℝ) / 2 - 1 < 0),
    ENNReal.mul_top hn.ne']

example : closedBetaPDF 1 (1 / 2) 1 = ∞ := by
  have hn : 0 < ENNReal.ofReal (1 / beta 1 (1 / 2)) :=
    ENNReal.ofReal_pos.mpr (one_div_pos.mpr (beta_pos (by norm_num) (by norm_num)))
  rw [closedBetaPDF, ite_eq_right (by norm_num), ite_eq_left rfl,
    ENNReal.zero_rpow_of_neg (by norm_num : (1 : ℝ) / 2 - 1 < 0), ENNReal.mul_top hn.ne']

example : closedBetaPDF 2 1 0 = 0 := by
  norm_num [closedBetaPDF, beta21]

-- Two different observations: the product of marginal mixtures, not a mixture of products.
private theorem mixed_sample_likelihood :
    mixed.likelihood (![quarter, half] : Fin 2 → I) = ENNReal.ofReal (5 / 8) := by
  norm_num [Model.likelihood, Fin.prod_univ_succ, belowCutoff, atCutoff, ← ENNReal.ofReal_mul]

private theorem regularCutoff : mixed.density half ∈ Set.Ioo 0 ∞ := by
  rw [atCutoff]; exact ⟨ENNReal.ofReal_pos.mpr (by norm_num), ENNReal.ofReal_lt_top⟩

example : mixed.responsibilities half regularCutoff none = ENNReal.ofReal (2 / 5) := by
  rw [Model.responsibilities_apply, atCutoff]
  norm_num [Model.componentPDF, mixed, weights, half, paretoPDF, paretoPDFReal,
    Real.rpow_neg (by norm_num : 0 ≤ (1 : ℝ) / 2), Real.rpow_two, ← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_div_of_pos]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private def uniformOnly : Model 1 where
  scale := ⟨1 / 2, by norm_num⟩
  shape := ⟨1, zero_lt_one⟩
  a _ := ⟨1, zero_lt_one⟩
  b _ := ⟨1, zero_lt_one⟩
  weight := PMF.pure (some 0)

-- A Beta shape can have infinite endpoint density; a zero-weight component still contributes zero.
example : ({ uniformOnly with
      a := fun _ => ⟨1 / 2, by norm_num⟩
      weight := PMF.pure none } : Model 1).density 0 = 0 := by
  norm_num [Model.density_eq, uniformOnly, PMF.pure_apply, paretoPDF, paretoPDFReal,
    Fin.sum_univ_succ]

private def threeQuarters : I := ⟨3 / 4, by constructor <;> norm_num⟩

-- The two observations have mean 1/2 and variance 1/16, hence both fitted shapes are 3/2.
example : uniformOnly.betaMomentUpdate (![quarter, threeQuarters] : Fin 2 → I)
    (fun _ => PMF.pure (some 0)) 0 = some (3 / 2, 3 / 2) := by
  norm_num [Model.betaMomentUpdate, uniformOnly, quarter, threeQuarters, PMF.pure_apply,
    Fin.sum_univ_succ]

example : uniformOnly.betaMomentUpdate (fun _ : Fin 2 => half)
    (fun _ => PMF.pure (some 0)) 0 = none := by
  norm_num [Model.betaMomentUpdate, uniformOnly, half, PMF.pure_apply, Fin.sum_univ_succ]

private def tailData : Fin 2 → I := ![half, 1]

private theorem cutoff_tailData : sampleCutoff tailData = half := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem tailData (Finset.mem_univ (0 : Fin 2)))
  · obtain ⟨i, -, h⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image tailData) _)
    change half ≤ sampleCutoff tailData
    rw [show sampleCutoff tailData = tailData i from h.symm]
    fin_cases i
    · exact le_rfl
    · exact le_top

-- The sample minimum contributes its responsibility to the numerator but zero to the denominator.
example : paretoShapeUpdate tailData (fun _ => PMF.pure (none : Option (Fin 1))) =
    some (2 / Real.log 2) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [paretoShapeUpdate, cutoff_tailData]
  norm_num [tailData, half, Fin.sum_univ_succ, PMF.pure_apply, hp]

-- Positive tail probability is removed before renormalizing the two remaining responsibilities.
example : reducedRowEntropy weights = Real.negMulLog (1 / 3) + Real.negMulLog (2 / 3) := by
  have keep : ∃ j, weights none < weights (some j) := by
    refine ⟨1, ?_⟩
    norm_num [weights, ENNReal.ofReal_lt_ofReal_iff_of_nonneg]
  rw [reducedRowEntropy, ite_eq_left keep]
  norm_num [weights, Fin.sum_univ_succ]

example : reducedRowEntropy (PMF.pure (none : Option (Fin 2))) = 0 := by
  simp [reducedRowEntropy, PMF.pure_apply]

-- With two uniform observations the negative log-likelihood is zero. The BIC penalties of
-- the two fitted families remain different at the same zero-tail parameter point.
private theorem uniformHalf : uniformOnly.density half = 1 := by
  norm_num [Model.density_eq, uniformOnly, PMF.pure_apply, closedBetaPDF, betaPDF, betaPDFReal,
    half, beta11, Fin.sum_univ_succ]

private theorem uniformRegular : uniformOnly.density half ∈ Set.Ioo 0 ∞ := by
  rw [uniformHalf]; exact ⟨zero_lt_one, ENNReal.one_lt_top⟩

example : uniformOnly.score (fun _ : Fin 2 => half) (fun _ => uniformRegular) false
    (by simp [uniformOnly, PMF.pure_apply]) .bic = 2 * Real.log 2 := by
  norm_num [Model.score, uniformHalf]

example : uniformOnly.score (fun _ : Fin 2 => half) (fun _ => uniformRegular) true
    (by simp) .bic = 5 * Real.log 2 := by
  norm_num [Model.score, uniformHalf]

-- Below the cutoff the two Betas contribute equally: their full entropy is log 2,
-- not zero and not twice the assignment entropy in the ICL penalty.
private theorem regularQuarter : mixed.density quarter ∈ Set.Ioo 0 ∞ := by
  rw [belowCutoff]; exact ⟨ENNReal.ofReal_pos.mpr (by norm_num), ENNReal.ofReal_lt_top⟩

private theorem quarterPost (j : Option (Fin 2)) :
    (mixed.responsibilities quarter regularQuarter j).toReal =
      (if j.isNone then 0 else 1 / 2) := by
  rw [Model.responsibilities_apply, belowCutoff]
  rcases j with _ | j
  · norm_num [Model.componentPDF, mixed, weights, quarter, paretoPDF, paretoPDFReal]
  · fin_cases j <;>
      norm_num [Model.componentPDF, mixed, weights, quarter, closedBetaPDF, betaPDF, betaPDFReal,
        beta11, beta21, ENNReal.toReal_div, ENNReal.toReal_mul]

example : mixed.score (fun _ : Fin 1 => quarter) (fun _ => regularQuarter) true (by simp) .icl =
    mixed.score (fun _ : Fin 1 => quarter) (fun _ => regularQuarter) true (by simp) .bic +
      Real.log 2 := by
  simp only [Model.score, quarterPost, Fintype.sum_option, Fin.sum_univ_succ]
  norm_num [Real.negMulLog_def, Real.log_div]
  ring

-- At the cutoff the tail ties the largest Beta and wins that tie. The reduced penalty
-- drops the whole row, even though its two Beta contributions are both positive.
example : mixed.score (fun _ : Fin 1 => half) (fun _ => regularCutoff) true (by simp) .reducedICL =
    mixed.score (fun _ : Fin 1 => half) (fun _ => regularCutoff) true (by simp) .bic := by
  have drop : ¬ ∃ j, mixed.responsibilities half regularCutoff none <
      mixed.responsibilities half regularCutoff (some j) := by
    rintro ⟨j, hj⟩
    simp only [Model.responsibilities_apply, atCutoff] at hj
    fin_cases j <;>
      norm_num [Model.componentPDF, mixed, weights, half, closedBetaPDF, paretoPDF, paretoPDFReal,
        betaPDF, betaPDFReal, beta11, beta21, Real.rpow_neg (by norm_num : 0 ≤ (1 : ℝ) / 2),
        Real.rpow_two, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_div_of_pos] at hj
    all_goals
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_div_of_pos (by norm_num)] at hj
      norm_num [ENNReal.ofReal_lt_ofReal_iff_of_nonneg, ← ENNReal.ofReal_div_of_pos] at hj
  simp only [Model.score, reducedRowEntropy, ite_eq_right drop, Finset.sum_const_zero, add_zero]

end Domains.Biology.CancerGenomics.ParetoBetaSpectrum.Tests
