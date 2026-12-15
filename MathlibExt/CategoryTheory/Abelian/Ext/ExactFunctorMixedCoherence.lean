/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorMixedComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionCompositionLaws

/-!
# Native Yoneda and functor coherence for actual mixed transport

Actual exact-functor comparison data retains native mixed products.
Identity and composite exact functors give their original class maps,
and a natural transformation between exact functors is balanced by
actual target source/coefficient comparison maps.

The existing native Ext.mapExactFunctor product, identity, composition
and natural-transformation laws prove these class identities through the
injective supplied mixed reader. No intrinsic Ext map is duplicated,
and no image-projectivity/injectivity or output-Iso premise is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ExactFunctorMixedComparison

universe u v u' v' u'' v'' w w' w''

section Products

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y Z : C} {P : ProjectiveResolution X} {I : InjectiveResolution Y}
  {T : ProjectiveResolution Y} {K : InjectiveResolution Z}
  {Q : ProjectiveResolution (F.obj X)} {J : InjectiveResolution (F.obj Y)}
  {U : ProjectiveResolution (F.obj Y)} {L : InjectiveResolution (F.obj Z)}

/-- Any actual supplied comparisons retain the native mixed Yoneda product. -/
theorem mapClass_comp
    (c₁ : ExactFunctorMixedComparison F P I Q J)
    (c₂ : ExactFunctorMixedComparison F T K U L)
    (c₃ : ExactFunctorMixedComparison F P K Q L)
    (n m p : ℕ) (h : n + m = p)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ))
    (z' : CohomologyClass T.cochainComplex K.cochainComplex (m : ℤ)) :
    c₃.mapClass p (ProjectiveResolution.mixedCohomologyComp P I T K n m p h z z') =
      ProjectiveResolution.mixedCohomologyComp Q J U L n m p h
        (c₁.mapClass n z) (c₂.mapClass m z') := by
  apply ProjectiveResolution.mixedExtClass_injective Q L p
  rw [mapClass_ext_read, ProjectiveResolution.mixedCohomologyComp_ext_read,
    Ext.mapExactFunctor_comp, ProjectiveResolution.mixedCohomologyComp_ext_read,
    mapClass_ext_read, mapClass_ext_read]

end Products

section Identity

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} {P : ProjectiveResolution X} {I : InjectiveResolution Y}

/-- Any actual identity-functor comparisons retain the original given mixed class. -/
theorem mapClass_identity (c : ExactFunctorMixedComparison (𝟭 C) P I P I) (n : ℕ)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    c.mapClass n z = z := by
  apply ProjectiveResolution.mixedExtClass_injective P I n
  rw [mapClass_ext_read, Ext.id_mapExactFunctor]

end Identity

section Composition

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w''} E]
  {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {G : D ⥤ E} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} {P : ProjectiveResolution X} {I : InjectiveResolution Y}
  {Q : ProjectiveResolution (F.obj X)} {J : InjectiveResolution (F.obj Y)}
  {T : ProjectiveResolution (G.obj (F.obj X))} {K : InjectiveResolution (G.obj (F.obj Y))}

/-- Any actual direct and successive comparison data retain native composite-functor transport. -/
theorem mapClass_functor_comp
    (cF : ExactFunctorMixedComparison F P I Q J)
    (cG : ExactFunctorMixedComparison G Q J T K)
    (cFG : ExactFunctorMixedComparison (F ⋙ G) P I T K) (n : ℕ)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    cFG.mapClass n z = cG.mapClass n (cF.mapClass n z) := by
  apply ProjectiveResolution.mixedExtClass_injective T K n
  rw [mapClass_ext_read, mapClass_ext_read, mapClass_ext_read, Ext.comp_mapExactFunctor]

end Composition

section NaturalTransformation

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} {P : ProjectiveResolution X} {I : InjectiveResolution Y}
  {Q : ProjectiveResolution (F.obj X)} {J : InjectiveResolution (F.obj Y)}
  {T : ProjectiveResolution (G.obj X)} {K : InjectiveResolution (G.obj Y)}

/-- Actual model comparisons balance an arbitrary natural transformation of exact functors. -/
theorem mapClass_natTrans
    (cF : ExactFunctorMixedComparison F P I Q J)
    (cG : ExactFunctorMixedComparison G P I T K) (τ : F ⟶ G)
    (χ : Q.cochainComplex ⟶ T.cochainComplex)
    (hχ : χ ≫ T.π' = Q.π' ≫ (singleFunctor D 0).map (τ.app X))
    (σ : J.cochainComplex ⟶ K.cochainComplex)
    (hσ : J.ι' ≫ σ = (singleFunctor D 0).map (τ.app Y) ≫ K.ι')
    (n : ℕ) (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    CohomologyClass.postcompMap σ (cF.mapClass n z) =
      CohomologyClass.precompMap χ (cG.mapClass n z) := by
  apply ProjectiveResolution.mixedExtClass_injective Q K n
  rw [ProjectiveResolution.mixedExtClass_postcomp Q J n K (τ.app Y) σ hσ,
    ProjectiveResolution.mixedExtClass_precomp T K n Q (τ.app X) χ hχ,
    mapClass_ext_read, mapClass_ext_read]
  exact Ext.mapExactFunctor_comp_mk₀_natTransApp (ProjectiveResolution.mixedExtClass P I n z) τ

end NaturalTransformation

end CategoryTheory.ExactFunctorMixedComparison
