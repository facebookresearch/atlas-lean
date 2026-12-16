/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.ChenSteinPoissonApproximationDefs
import Mathlib.Analysis.Real.Cardinality

namespace MathlibExtTest.Probability.ChenSteinPoissonApproximationDefs

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open ProbabilityTheory.ChenStein

/-! ### Means of variables with values in `{0, 1}` -/

/-- The variable equal to `1` everywhere. -/
private def one (_ : Unit) (_ : Bool) : ℕ := 1

/-- Under a Dirac mass the mean of the variable equal to `1` is `1`, so `pr_le_one` is sharp. -/
example : pr (Measure.dirac true) one () = 1 := by
  simp [pr, one]

example : pr (Measure.dirac true) one () ≤ 1 :=
  pr_le_one (fun _ _ => le_rfl) ()

/-- `pr_le_one` also takes the zero measure, which is not a probability measure. -/
example (X : Unit → Bool → ℕ) (hX : ∀ a ω, X a ω ≤ 1) : pr (0 : Measure Bool) X () ≤ 1 :=
  pr_le_one hX ()

/-- Under three times a Dirac mass, a finite measure that is not a probability measure, the mean
of the variable equal to `1` is `3`: it is finite, as `pr_ne_top` says, but not at most `1`. -/
example : pr ((3 : ℝ≥0) • Measure.dirac true) one () = 3 := by
  simp [pr, one]

example : pr ((3 : ℝ≥0) • Measure.dirac true) one () ≠ ∞ :=
  pr_ne_top (fun _ _ => le_rfl) ()

/-! ### Countability of the index set -/

/-- No dependent Bernoulli setting is indexed by the real numbers. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℕ) (B : ℝ → Set ℝ) :
    ¬ BernoulliSetting P X B := fun hX =>
  Cardinal.not_countable_real (Set.countable_univ_iff.mpr hX.countable)

/-! ### Countable sums of natural numbers in `ℕ∞` -/

/-- A finite sum keeps its value: `0 + 1 + 2 = 3`. -/
example : ((∑' i : Fin 3, ((i : ℕ) : ℕ∞) : ℕ∞) : ℝ≥0∞) = 3 := by
  rw [toENNReal_tsum, tsum_fintype, Fin.sum_univ_three]
  norm_num

/-- An infinite sum of ones is `∞` in both places. -/
example : ((∑' _ : ℕ, (1 : ℕ∞) : ℕ∞) : ℝ≥0∞) = ∞ := by
  rw [toENNReal_tsum]
  simp

/-- The finite part of `0 + 1 + 2` is `3`. -/
example : (((∑' i : Fin 3, ((i : ℕ) : ℕ∞)).toNat : ℕ) : ℝ) = 3 := by
  rw [toNat_tsum_natCast, tsum_fintype, Fin.sum_univ_three]
  norm_num

/-- An infinite sum of ones has finite part `0`, and so has the real series, which diverges. -/
example : (((∑' _ : ℕ, ((1 : ℕ) : ℕ∞)).toNat : ℕ) : ℝ) = 0 := by
  rw [toNat_tsum_natCast]
  simp [tsum_const]

/-- The number of events, among countably many measurable ones, that occur is measurable. -/
example {Ω : Type*} [MeasurableSpace Ω] (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    Measurable fun ω => ∑' i, (((A i).indicator (fun _ => (1 : ℕ)) ω : ℕ) : ℕ∞) :=
  measurable_tsum_natCast fun i => measurable_const.indicator (hA i)

end MathlibExtTest.Probability.ChenSteinPoissonApproximationDefs
