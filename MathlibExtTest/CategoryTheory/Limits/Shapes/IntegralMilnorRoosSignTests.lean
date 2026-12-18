/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeMilnorSign
public import MathlibExtTest.CategoryTheory.Limits.Shapes.IntegralDoublingLimOneTests
public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# The native Milnor sign on an original nonzero integral quotient class

The original doubling tower has the actual alternating integral representative and a nonzero
native lim-one class of order three. The comparison of its native Milnor and direct Roos
readers sends that original class to its negative, which is different from the original class.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.SequentialCofree

namespace MathlibExtTest.IntegralMilnorRoosSign

open IntegralDoublingLimOne

/-- The actual two native homology readers on the same original doubling-tower limit. -/
def comparison : sequentialLimOne tower ⟶ sequentialLimOne tower :=
  (integerMilnorHomologyOneIso (ModuleCat.{0} ℤ) tower).inv ≫
    (integerLimitHomologyOneIso (ModuleCat.{0} ℤ) tower).hom

/-- The comparison is the negative identity, derived from the original connecting representative.
-/
theorem comparison_eq_neg_id : comparison = -𝟙 (sequentialLimOne tower) :=
  integerMilnorInv_direct_eq_neg_id (ModuleCat.{0} ℤ) tower

/-- The original nonzero alternating quotient class is sent to its negative. -/
theorem comparison_original_class : comparison.hom alternatingClass = -alternatingClass := by
  simp only [comparison_eq_neg_id, ModuleCat.hom_neg, ModuleCat.hom_id,
    LinearMap.neg_apply, LinearMap.id_apply]

/-- Three annihilates the original class, while nonzeroness forbids equality with its negative.
-/
theorem original_class_neg_ne : -alternatingClass ≠ alternatingClass := by
  intro h
  have h2 : alternatingClass + alternatingClass = 0 := by
    simpa only [h] using neg_add_cancel alternatingClass
  have h3 : (alternatingClass + alternatingClass) + alternatingClass = 0 := by
    have h3 := alternatingClass_three
    change (Nat.succ (Nat.succ (Nat.succ 0))) • alternatingClass = 0 at h3
    simpa only [succ_nsmul, zero_nsmul, zero_add] using h3
  apply alternatingClass_ne_zero
  calc
    alternatingClass = 0 + alternatingClass := (zero_add _).symm
    _ = (alternatingClass + alternatingClass) + alternatingClass := by rw [h2]
    _ = 0 := h3

/-- The actual original integral class detects the sign; the two readers do not fix this class.
-/
theorem comparison_original_class_not_fixed :
    comparison.hom alternatingClass ≠ alternatingClass := by
  rw [comparison_original_class]
  exact original_class_neg_ne

end MathlibExtTest.IntegralMilnorRoosSign
