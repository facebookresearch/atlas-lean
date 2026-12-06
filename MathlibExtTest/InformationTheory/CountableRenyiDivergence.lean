/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CountableRenyiDivergence
import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.ProbabilityMassFunction.Monad

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.InformationTheory.RenyiDivergence

namespace MathlibExtTest.InformationTheory.CountableRenyiDivergence

/-- Distinct point masses: the atom discarded by a sum on the reference support is decisive. -/
example : renyiMoment (PMF.pure (0 : ℕ)).toMeasure (PMF.pure 1).toMeasure 2 = ∞ := by
  rw [renyiMoment_toMeasure_eq_tsum _ _ (by norm_num)]
  apply top_unique
  simp [PMF.pure_apply]

/-- Probability mass function of a geometric law on the number of failures. -/
private noncomputable abbrev geometricLaw (p : unitInterval) : PMF ℕ := (geometricMeasure p).toPMF

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev threeQuarters : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩

private lemma half_ne_zero : half ≠ 0 :=
  fun h => (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)

private lemma threeQuarters_ne_zero : threeQuarters ≠ 0 :=
  fun h => (by norm_num : (3 / 4 : ℝ) ≠ 0) (congrArg Subtype.val h)

private lemma geometric_term (n : ℕ) : geometricLaw half n *
    (geometricLaw half n / geometricLaw threeQuarters n) = ENNReal.ofReal (1 / 3) := by
  have h (r : unitInterval) (hr : r ≠ 0) : geometricLaw r n =
      ENNReal.ofReal ((1 - (r : ℝ)) ^ n * r) := geometricMeasure_singleton hr n
  rw [h half half_ne_zero, h threeQuarters threeQuarters_ne_zero]
  change ENNReal.ofReal ((1 - 1 / 2 : ℝ) ^ n * (1 / 2)) *
    (ENNReal.ofReal ((1 - 1 / 2 : ℝ) ^ n * (1 / 2)) /
      ENNReal.ofReal ((1 - 3 / 4 : ℝ) ^ n * (3 / 4))) = _
  norm_num only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num]
  rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, Nat.mul_comm 2 n, pow_mul]
  field_simp
  ring

/-- A divergent series, not a support failure: each reference atom has positive mass. -/
example : (geometricLaw half).toMeasure ≪ (geometricLaw threeQuarters).toMeasure ∧
    renyiDiv (geometricLaw half).toMeasure (geometricLaw threeQuarters).toMeasure 2 = ⊤ := by
  constructor
  · apply PMF.toMeasure_absolutelyContinuous_iff.mpr
    intro n _
    apply ((geometricLaw threeQuarters).mem_support_iff n).mpr
    change geometricMeasure threeQuarters {n} ≠ 0
    rw [geometricMeasure_singleton threeQuarters_ne_zero]
    exact (ENNReal.ofReal_pos.mpr (geometricMeasure_pos threeQuarters_ne_zero
      (fun h => (by norm_num : (3 / 4 : ℝ) ≠ 1) (congrArg Subtype.val h)) n)).ne'
  · rw [renyiDiv_toMeasure_eq_log_tsum _ _ (by norm_num : (1 : ℝ) < 2)]
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, inv_one, EReal.coe_one,
      one_mul, geometric_term]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num : ENNReal.ofReal (1 / 3) ≠ 0),
      ENNReal.log_top]

/-- Common null atoms make no contribution even though there are infinitely many of them. -/
example : renyiMoment (PMF.pure (0 : ℕ)).toMeasure (PMF.pure 0).toMeasure 2 = 1 := by
  rw [renyiMoment_toMeasure_eq_tsum _ _ (by norm_num : (1 : ℝ) < 2),
    tsum_eq_single 0 (fun n hn => by simp [PMF.pure_apply_of_ne _ _ hn])]
  simp [PMF.pure_apply]

end MathlibExtTest.InformationTheory.CountableRenyiDivergence
