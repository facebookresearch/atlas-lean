/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the ATLAS development in PR #6275:
https://github.com/facebookresearch/atlas-lean/blob/cf9dc0e690eabebfa763b01cf3492e08ef822c88/MathlibExt/CategoryTheory/MorphismProperty/Factorization/GivenDataEquality.lean
The linked source has the same Meta copyright and ATLAS license as this file.
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Factorization

/-!
# Equality of entire given functorial factorization data

The middle functor and its two natural transformations determine the record;
its class-membership and factorization fields are proof irrelevant.
-/

@[expose] public section

set_option autoImplicit false
universe u v

open CategoryTheory

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type u} [Category.{v} C] {W₁ W₂ : MorphismProperty C}

/-- If `first.Z = second.Z`, `HEq first.i second.i`, and `HEq first.p second.p`, then `first =
second`; the class and factorization proofs are proof irrelevant. -/
theorem eq_of_middle_and_heq_natural_maps
    (first second : FunctorialFactorizationData W₁ W₂)
    (middle : first.Z = second.Z) (inclusion : HEq first.i second.i)
    (projection : HEq first.p second.p) : first = second := by
  cases first
  cases second
  cases middle
  cases inclusion
  cases projection
  rfl

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
