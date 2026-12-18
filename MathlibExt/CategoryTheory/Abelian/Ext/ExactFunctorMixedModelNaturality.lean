/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorMixedComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionNaturality

/-!
# Original source and coefficient model maps under exact functor transport

Actual comparison maps in the source category and compatible supplied
comparison maps in the target category retain the same mapped mixed
class. The exact functor acts on the original source/coefficient arrows;
its chosen image-model comparisons may be arbitrary.

The existing mixed-reader naturality and native exact-functor Ext map
prove the full two-variable class square. No preservation of resolved
objects or desired model-comparison equality is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ExactFunctorMixedComparison

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X X' Y Y' : C}
  {P : ProjectiveResolution X} {I : InjectiveResolution Y}
  {P' : ProjectiveResolution X'} {I' : InjectiveResolution Y'}
  {Q : ProjectiveResolution (F.obj X)} {J : InjectiveResolution (F.obj Y)}
  {Q' : ProjectiveResolution (F.obj X')} {J' : InjectiveResolution (F.obj Y')}

/-- Actual source/target comparison chain maps retain the functor-image class in both variables. -/
theorem mapClass_model_maps
    (c : ExactFunctorMixedComparison F P I Q J)
    (c' : ExactFunctorMixedComparison F P' I' Q' J')
    (f : X' ⟶ X) (g : Y ⟶ Y')
    (a : P'.cochainComplex ⟶ P.cochainComplex)
    (ha : a ≫ P.π' = P'.π' ≫ (singleFunctor C 0).map f)
    (b : I.cochainComplex ⟶ I'.cochainComplex)
    (hb : I.ι' ≫ b = (singleFunctor C 0).map g ≫ I'.ι')
    (u : Q'.cochainComplex ⟶ Q.cochainComplex)
    (hu : u ≫ Q.π' = Q'.π' ≫ (singleFunctor D 0).map (F.map f))
    (v : J.cochainComplex ⟶ J'.cochainComplex)
    (hv : J.ι' ≫ v = (singleFunctor D 0).map (F.map g) ≫ J'.ι')
    (n : ℕ) (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    c'.mapClass n (CohomologyClass.postcompMap b (CohomologyClass.precompMap a z)) =
      CohomologyClass.postcompMap v (CohomologyClass.precompMap u (c.mapClass n z)) := by
  apply ProjectiveResolution.mixedExtClass_injective Q' J' n
  rw [mapClass_ext_read,
    ProjectiveResolution.mixedExtClass_precomp_postcomp P I n P' I' f g a ha b hb,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    ProjectiveResolution.mixedExtClass_precomp_postcomp Q J n Q' J'
      (F.map f) (F.map g) u hu v hv, mapClass_ext_read]

end CategoryTheory.ExactFunctorMixedComparison
