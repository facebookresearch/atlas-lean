/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.NativeComparisonLocalTargetReflection
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Locally injective target projection despite global nonfaithfulness

The projection E:C×D→C forgets every D-arrow and need not be faithful.
For an original target object (X,Z) whose D-component is zero, however,
original maps into that object have unique D-components. Thus E.map is
injective on those Hom sets; the dual statement holds for maps out of an
object with zero D-component. This gives structural local target reflection
without global faithfulness, using actual original product-category maps.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {X : C × D}

/-- **Actual product target projection is injective on arrows into a zero second component.**
For X=(X₁,X₂) with IsZero X₂, arrows a,b:Z→X have equal second
components by native zero-target uniqueness. If their first components agree,
native product Hom extensionality gives a=b. This local actual-map condition
requires no global projection faithfulness or expected comparison outcome premise.

Source: derived here.
-/
theorem prod_fst_maps_into_injective_of_isZero_snd (hX : IsZero X.2)
    {Z : C × D} (a b : Z ⟶ X)
    (hab : (CategoryTheory.Prod.fst C D).map a = (CategoryTheory.Prod.fst C D).map b) : a = b := by
  apply Prod.ext
  · exact hab
  · exact hX.eq_of_tgt _ _

/-- **Actual product target projection is injective on arrows out of a zero second component.**
For X with IsZero X₂, arrows a,b:X→Z have unique second components.
Equality under the first projection therefore gives equality in C×D without
assuming global faithfulness, target kernel preservation or a recovered-arrow outcome
as a hypothesis.

Source: derived here.
-/
theorem prod_fst_maps_out_injective_of_isZero_snd (hX : IsZero X.2)
    {Z : C × D} (a b : X ⟶ Z)
    (hab : (CategoryTheory.Prod.fst C D).map a = (CategoryTheory.Prod.fst C D).map b) : a = b := by
  apply Prod.ext
  · exact hab
  · exact hX.eq_of_src _ _

end CategoryTheory.Limits
