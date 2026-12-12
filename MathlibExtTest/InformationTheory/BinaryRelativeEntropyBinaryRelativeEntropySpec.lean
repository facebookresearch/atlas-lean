/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryRelativeEntropyBinaryRelativeEntropySpec

namespace MathlibExtTest.InformationTheory.BinaryRelativeEntropyBinaryRelativeEntropySpec

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev third : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
private lemma hh : ((half : unitInterval) : ℝ) = 1 / 2 := rfl
private lemma ht : ((third : unitInterval) : ℝ) = 1 / 3 := rfl
private lemma half_ne_zero : half ≠ 0 :=
  fun h => (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)
private lemma half_ne_one : half ≠ 1 :=
  fun h => (by norm_num : (1 / 2 : ℝ) ≠ 1) (congrArg Subtype.val h)
private lemma third_ne_zero : third ≠ 0 :=
  fun h => (by norm_num : (1 / 3 : ℝ) ≠ 0) (congrArg Subtype.val h)
private lemma third_ne_one : third ≠ 1 :=
  fun h => (by norm_num : (1 / 3 : ℝ) ≠ 1) (congrArg Subtype.val h)

/-- On the open unit square the divergence is the real logarithmic formula. -/
example : InformationTheory.binaryRelativeEntropy half third =
    ((((1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (1 / 3 : ℝ)) +
      (1 - 1 / 2) * Real.log ((1 - 1 / 2) / (1 - 1 / 3)) : ℝ)) : EReal) := by
  have h := (InformationTheory.binaryRelativeEntropy_spec half third).2.2.2.1
    (by rw [hh]; norm_num) (by rw [hh]; norm_num) (by rw [ht]; norm_num)
    (by rw [ht]; norm_num)
  rw [h, hh, ht]

/-- At `p = 0` with interior `q`, only the second term contributes. -/
example : InformationTheory.binaryRelativeEntropy 0 third =
    ((Real.log (3 / 2) : ℝ) : EReal) := by
  have h := (InformationTheory.binaryRelativeEntropy_spec 0 third).2.2.2.2.1
  rw [h, ite_eq_right third_ne_one, ht]
  congr 1
  congr 1
  norm_num

/-- At `p = 0` and `q = 1` the second term is infinite. -/
example : InformationTheory.binaryRelativeEntropy 0 1 = ⊤ := by
  have h := (InformationTheory.binaryRelativeEntropy_spec 0 1).2.2.2.2.1
  rw [h, ite_eq_left rfl]

/-- At `p = 1` with interior `q`, only the first term contributes. -/
example : InformationTheory.binaryRelativeEntropy 1 third =
    ((Real.log 3 : ℝ) : EReal) := by
  have h := (InformationTheory.binaryRelativeEntropy_spec 1 third).2.2.2.2.2.1
  rw [h, ite_eq_right third_ne_zero, ht]
  congr 1
  congr 1
  norm_num

/-- At `p = 1` and `q = 0` the first term is infinite. -/
example : InformationTheory.binaryRelativeEntropy 1 0 = ⊤ := by
  have h := (InformationTheory.binaryRelativeEntropy_spec 1 0).2.2.2.2.2.1
  rw [h, ite_eq_left rfl]

/-- At `q = 0` the divergence vanishes at `p = 0` and is infinite at `p = 1 / 2`. -/
example : InformationTheory.binaryRelativeEntropy 0 0 = 0 ∧
    InformationTheory.binaryRelativeEntropy half 0 = ⊤ := by
  have h0 := (InformationTheory.binaryRelativeEntropy_spec 0 0).2.2.2.2.2.2.1
  have h1 := (InformationTheory.binaryRelativeEntropy_spec half 0).2.2.2.2.2.2.1
  constructor
  · rw [h0, ite_eq_left rfl]
  · rw [h1, ite_eq_right half_ne_zero]

/-- At `q = 1` the divergence vanishes at `p = 1` and is infinite at `p = 1 / 2`. -/
example : InformationTheory.binaryRelativeEntropy 1 1 = 0 ∧
    InformationTheory.binaryRelativeEntropy half 1 = ⊤ := by
  have h0 := (InformationTheory.binaryRelativeEntropy_spec 1 1).2.2.2.2.2.2.2.1
  have h1 := (InformationTheory.binaryRelativeEntropy_spec half 1).2.2.2.2.2.2.2.1
  constructor
  · rw [h0, ite_eq_left rfl]
  · rw [h1, ite_eq_right half_ne_one]

/-- The divergence is the relative entropy between the Bernoulli laws. -/
example : InformationTheory.binaryRelativeEntropy third half =
    (InformationTheory.klDiv
      (ProbabilityTheory.bernoulliMeasure true false third)
      (ProbabilityTheory.bernoulliMeasure true false half) : EReal) :=
  (InformationTheory.binaryRelativeEntropy_spec third half).2.2.2.2.2.2.2.2.1

/-- The divergence vanishes on the diagonal, here at `p = q = 1 / 2`. -/
example : InformationTheory.binaryRelativeEntropy half half = 0 := by
  have h := (InformationTheory.binaryRelativeEntropy_spec half half).2.2.2.2.2.2.2.2.1
  rw [h, InformationTheory.klDiv_self, EReal.coe_ennreal_zero]

/-- The divergence is nonnegative on a non-degenerate instance. -/
example : 0 ≤ InformationTheory.binaryRelativeEntropy half third :=
  (InformationTheory.binaryRelativeEntropy_spec half third).2.2.2.2.2.2.2.2.2

/-- Both terms and their sum stay strictly above negative infinity. -/
example : (⊥ : EReal) < InformationTheory.binaryRelativeEntropyTerm (half : ℝ) (third : ℝ) ∧
    (⊥ : EReal) < InformationTheory.binaryRelativeEntropyTerm (1 - (half : ℝ)) (1 - (third : ℝ)) ∧
    (⊥ : EReal) < InformationTheory.binaryRelativeEntropy half third := by
  have h := InformationTheory.binaryRelativeEntropy_spec half third
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end MathlibExtTest.InformationTheory.BinaryRelativeEntropyBinaryRelativeEntropySpec
