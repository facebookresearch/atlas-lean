/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactAdjunctionMixedPair
public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorMixedComparison

/-!
# Actual mixed cohomology products under paired adjunction transport

The unit-side map moves the F-image of the first class through the
adjunction; the counit-side map returns its native F-image. Actual
paired comparisons on the first and second models give these identities
on original mixed cohomology classes, beyond their Ext reader formulas.

Native adjunction Yoneda naturality and the injective mixed reader prove
both product squares. The comparison choices are arbitrary, and no
resolved-object preservation or equality of chosen chain maps is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ExactAdjunctionMixedPair

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {adj : F ⊣ G} {X X₂ : C} {Y : D}
  {A : ProjectiveResolution X} {B : InjectiveResolution X₂}
  {U : ProjectiveResolution X₂} {J : InjectiveResolution (G.obj Y)}
  {P : ProjectiveResolution (F.obj X)} {L : InjectiveResolution (F.obj X₂)}
  {T : ProjectiveResolution (F.obj X₂)} {I : InjectiveResolution Y}

/-- Actual unit-side paired transport retains the native left mixed-product square. -/
theorem toSource_product
    (cF : ExactFunctorMixedComparison F A B P L)
    (c : ExactAdjunctionMixedPair adj P I A J)
    (c₂ : ExactAdjunctionMixedPair adj T I U J)
    (n m p : ℕ) (h : n + m = p)
    (z : CohomologyClass A.cochainComplex B.cochainComplex (n : ℤ))
    (z' : CohomologyClass T.cochainComplex I.cochainComplex (m : ℤ)) :
    c.toSource p
      (ProjectiveResolution.mixedCohomologyComp P L T I n m p h (cF.mapClass n z) z') =
      ProjectiveResolution.mixedCohomologyComp A B U J n m p h z (c₂.toSource m z') := by
  apply ProjectiveResolution.mixedExtClass_injective A J p
  rw [toSource_ext_read, ProjectiveResolution.mixedCohomologyComp_ext_read,
    ExactFunctorMixedComparison.mapClass_ext_read, Adjunction.extEquiv_naturality_left,
    ProjectiveResolution.mixedCohomologyComp_ext_read, toSource_ext_read]

/-- Actual counit-side paired transport retains the native inverse left mixed-product square. -/
theorem toTarget_product
    (cF : ExactFunctorMixedComparison F A B P L)
    (c : ExactAdjunctionMixedPair adj P I A J)
    (c₂ : ExactAdjunctionMixedPair adj T I U J)
    (n m p : ℕ) (h : n + m = p)
    (z : CohomologyClass A.cochainComplex B.cochainComplex (n : ℤ))
    (z' : CohomologyClass U.cochainComplex J.cochainComplex (m : ℤ)) :
    c.toTarget p (ProjectiveResolution.mixedCohomologyComp A B U J n m p h z z') =
      ProjectiveResolution.mixedCohomologyComp P L T I n m p h
        (cF.mapClass n z) (c₂.toTarget m z') := by
  apply ProjectiveResolution.mixedExtClass_injective P I p
  rw [toTarget_ext_read, ProjectiveResolution.mixedCohomologyComp_ext_read,
    Adjunction.extEquiv_symm_naturality_left, ProjectiveResolution.mixedCohomologyComp_ext_read,
    ExactFunctorMixedComparison.mapClass_ext_read, toTarget_ext_read]

end CategoryTheory.ExactAdjunctionMixedPair
