/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactAdjunctionMixedRoundTrips
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionNaturality

/-!
# Original source and coefficient maps of paired mixed adjunction transport

Actual comparison chain maps on the C-models and D-models give their
original source and coefficient arrows. The unit-side and counit-side
mixed maps commute with these simultaneous changes. The comparison
choices in the two adjunction pairs may be independent.

Existing mixed-reader naturality and native left/right adjunction Ext
naturality prove the two class squares. Neither image-object preservation
nor equality between chosen comparison maps is required.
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
  {adj : F ⊣ G} {X X' : C} {Y Y' : D}
  {P : ProjectiveResolution (F.obj X)} {I : InjectiveResolution Y}
  {Q : ProjectiveResolution X} {J : InjectiveResolution (G.obj Y)}
  {P' : ProjectiveResolution (F.obj X')} {I' : InjectiveResolution Y'}
  {Q' : ProjectiveResolution X'} {J' : InjectiveResolution (G.obj Y')}

/-- Actual source/coefficient changes retain the paired unit-side mixed class. -/
theorem toSource_model_maps
    (c : ExactAdjunctionMixedPair adj P I Q J)
    (c' : ExactAdjunctionMixedPair adj P' I' Q' J')
    (f : X' ⟶ X) (g : Y ⟶ Y')
    (a : P'.cochainComplex ⟶ P.cochainComplex)
    (ha : a ≫ P.π' = P'.π' ≫ (singleFunctor D 0).map (F.map f))
    (b : I.cochainComplex ⟶ I'.cochainComplex)
    (hb : I.ι' ≫ b = (singleFunctor D 0).map g ≫ I'.ι')
    (a' : Q'.cochainComplex ⟶ Q.cochainComplex)
    (ha' : a' ≫ Q.π' = Q'.π' ≫ (singleFunctor C 0).map f)
    (b' : J.cochainComplex ⟶ J'.cochainComplex)
    (hb' : J.ι' ≫ b' = (singleFunctor C 0).map (G.map g) ≫ J'.ι')
    (n : ℕ) (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    c'.toSource n (CohomologyClass.postcompMap b (CohomologyClass.precompMap a z)) =
      CohomologyClass.postcompMap b' (CohomologyClass.precompMap a' (c.toSource n z)) := by
  apply ProjectiveResolution.mixedExtClass_injective Q' J' n
  rw [toSource_ext_read,
    ProjectiveResolution.mixedExtClass_precomp_postcomp P I n P' I' (F.map f) g a ha b hb,
    Adjunction.extEquiv_naturality_right₀, Adjunction.extEquiv_naturality_left₀,
    ProjectiveResolution.mixedExtClass_precomp_postcomp Q J n Q' J' f (G.map g)
      a' ha' b' hb', toSource_ext_read]

/-- Actual source/coefficient changes retain the paired counit-side mixed class. -/
theorem toTarget_model_maps
    (c : ExactAdjunctionMixedPair adj P I Q J)
    (c' : ExactAdjunctionMixedPair adj P' I' Q' J')
    (f : X' ⟶ X) (g : Y ⟶ Y')
    (a : P'.cochainComplex ⟶ P.cochainComplex)
    (ha : a ≫ P.π' = P'.π' ≫ (singleFunctor D 0).map (F.map f))
    (b : I.cochainComplex ⟶ I'.cochainComplex)
    (hb : I.ι' ≫ b = (singleFunctor D 0).map g ≫ I'.ι')
    (a' : Q'.cochainComplex ⟶ Q.cochainComplex)
    (ha' : a' ≫ Q.π' = Q'.π' ≫ (singleFunctor C 0).map f)
    (b' : J.cochainComplex ⟶ J'.cochainComplex)
    (hb' : J.ι' ≫ b' = (singleFunctor C 0).map (G.map g) ≫ J'.ι')
    (n : ℕ) (z : CohomologyClass Q.cochainComplex J.cochainComplex (n : ℤ)) :
    c'.toTarget n (CohomologyClass.postcompMap b' (CohomologyClass.precompMap a' z)) =
      CohomologyClass.postcompMap b (CohomologyClass.precompMap a (c.toTarget n z)) := by
  apply ProjectiveResolution.mixedExtClass_injective P' I' n
  rw [toTarget_ext_read,
    ProjectiveResolution.mixedExtClass_precomp_postcomp Q J n Q' J' f (G.map g)
      a' ha' b' hb',
    Adjunction.extEquiv_symm_naturality_right₀, Adjunction.extEquiv_symm_naturality_left₀,
    ProjectiveResolution.mixedExtClass_precomp_postcomp P I n P' I' (F.map f) g a ha b hb,
    toTarget_ext_read]

end CategoryTheory.ExactAdjunctionMixedPair
