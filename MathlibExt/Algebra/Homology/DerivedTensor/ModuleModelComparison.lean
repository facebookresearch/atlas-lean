/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ModuleReplacement

/-!
# Comparing the module factory to a supplied unbounded tensor model

The module factory exists using native projective resolutions, without a global replacement
model. If such an unbounded K-flat model is supplied, the actual projective augmentation and
its tensor computation roof identify the two module bifunctors. Tensor with a degree-zero
coefficient is identified with the actual coefficientwise complex; extension then identifies
that complex with the native module factory. All maps are natural in both modules.

A model comparison is proved from actual augmentation and lifting data. No desired comparison
isomorphism, nonzero homology class, or additional comparison-coherence law is assumed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

open KFlatReplacement

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

private lemma inverse_computation_square
    {D : Type*} [Category* D] {A A' B B' : D}
    (e : A ≅ B) (e' : A' ≅ B') (f : A ⟶ A') (g : B ⟶ B')
    (h : f ≫ e'.hom = e.hom ≫ g) : g ≫ e'.inv = e.inv ≫ f := by
  apply (cancel_epi e.hom).1
  rw [← Category.assoc, ← h]
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]

/-- Tensoring an actual projective cochain representative with a degree-zero coefficient
computes the independently constructed module factory, naturally in the coefficient. -/
def projectiveTensorToFactoryNatIso {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    KFlatReplacement.computedCoefficientFunctor (projectiveCochain Q) ≅
      (moduleDerivedTensorFactory R).obj M :=
  Functor.isoWhiskerRight (tensorSingleNatIso (projectiveCochain Q)) DerivedCategory.Q ≪≫
    Functor.isoWhiskerRight (coefficientMapExtensionNatIso Q.complex) DerivedCategory.Q ≪≫
      (moduleTensorProjectiveComputationIso R Q).symm

/-- The actual projective tensor-to-factory comparison respects every compatible actual
projective lift and the original module map. -/
theorem projectiveTensorToFactoryNatIso_object_naturality
    {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M')
    (φ : Q.complex ⟶ Q'.complex)
    (comm : φ.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ f) (N : ModuleCat.{u} R) :
    DerivedCategory.Q.map
        (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat ▷
          (moduleComplex (R := R)).obj N) ≫
      (projectiveTensorToFactoryNatIso Q').hom.app N =
    (projectiveTensorToFactoryNatIso Q).hom.app N ≫
      ((moduleDerivedTensorFactory R).map f).app N := by
  let c := HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat
  let H := (curriedTensor (ModuleCat.{u} R)).flip.obj N
  have hid : coefficientCochainMap (𝟙 N) (projectiveCochain Q') = 𝟙 _ := by
    ext j
    change (projectiveCochain Q').X j ◁ 𝟙 N = 𝟙 _
    exact whiskerLeft_id _ _
  have hsingle := tensorSingleIso_hom_naturality c (𝟙 N)
  rw [Functor.map_id, tensorHom_id, hid, Category.comp_id] at hsingle
  have hsingleQ := congrArg DerivedCategory.Q.map hsingle
  simp only [Functor.map_comp] at hsingleQ
  have hextQ := congrArg DerivedCategory.Q.map (mapExtensionIso_object_naturality H φ)
  simp only [Functor.map_comp] at hextQ
  have hfactory := inverse_computation_square
    ((moduleTensorProjectiveComputationIso R Q).app N)
    ((moduleTensorProjectiveComputationIso R Q').app N)
    (((moduleDerivedTensorFactory R).map f).app N)
    (DerivedCategory.Q.map (HomologicalComplex.extendMap
      ((coefficientComplexMap φ).app N) ComplexShape.embeddingDownNat))
    (moduleTensorProjectiveComputationIso_object_naturality f Q Q' φ comm N)
  change DerivedCategory.Q.map (c ▷ (moduleComplex (R := R)).obj N) ≫
      (DerivedCategory.Q.map (tensorSingleIso (projectiveCochain Q') N).hom ≫
        DerivedCategory.Q.map (mapExtensionIso H Q'.complex).hom ≫
          (moduleTensorProjectiveComputationIso R Q').inv.app N) =
    (DerivedCategory.Q.map (tensorSingleIso (projectiveCochain Q) N).hom ≫
      DerivedCategory.Q.map (mapExtensionIso H Q.complex).hom ≫
        (moduleTensorProjectiveComputationIso R Q).inv.app N) ≫ _
  rw [← Category.assoc, hsingleQ, Category.assoc, ← Category.assoc
    (DerivedCategory.Q.map ((coefficientCochainFunctor N).map c)),
    hextQ, Category.assoc, hfactory]
  simp only [Category.assoc]

namespace KFlatReplacement

variable (P : KFlatReplacement R)

/-- A supplied unbounded model compares to the independently constructed module factory
by its actual projective computation. Only P supplies the global unbounded data. -/
def moduleFactoryComparisonNatIso {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    P.derivedTensorModules.obj M ≅ (moduleDerivedTensorFactory R).obj M := by
  letI : IsKFlat (projectiveCochain Q) := P.isKFlat_extend_projective Q.complex
  exact P.computationNatIso (projectiveAugmentation Q) ≪≫
    projectiveTensorToFactoryNatIso Q

/-- The model-to-factory comparison preserves every coefficient-module map. -/
theorem moduleFactoryComparisonNatIso_coefficient_naturality
    {M N N' : ModuleCat.{u} R} (Q : ProjectiveResolution M) (g : N ⟶ N') :
    (P.derivedTensorModules.obj M).map g ≫
        (P.moduleFactoryComparisonNatIso Q).hom.app N' =
      (P.moduleFactoryComparisonNatIso Q).hom.app N ≫
        ((moduleDerivedTensorFactory R).obj M).map g :=
  (P.moduleFactoryComparisonNatIso Q).hom.naturality g

/-- The comparison also preserves every actual object map, computed by any compatible
projective lift. This is earned from the actual augmentation square. -/
theorem moduleFactoryComparisonNatIso_object_naturality
    {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M')
    (φ : Q.complex ⟶ Q'.complex)
    (comm : φ.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ f) (N : ModuleCat.{u} R) :
    (P.derivedTensorModules.map f).app N ≫
        (P.moduleFactoryComparisonNatIso Q').hom.app N =
      (P.moduleFactoryComparisonNatIso Q).hom.app N ≫
        ((moduleDerivedTensorFactory R).map f).app N := by
  letI : IsKFlat (projectiveCochain Q) := P.isKFlat_extend_projective Q.complex
  letI : IsKFlat (projectiveCochain Q') := P.isKFlat_extend_projective Q'.complex
  change (P.derivedTensorModules.map f).app N ≫
      ((P.computationIso (projectiveAugmentation Q') N).hom ≫
        (projectiveTensorToFactoryNatIso Q').hom.app N) =
    ((P.computationIso (projectiveAugmentation Q) N).hom ≫
      (projectiveTensorToFactoryNatIso Q).hom.app N) ≫ _
  rw [← Category.assoc, P.computationIso_object_naturality
      (projectiveAugmentation Q) (projectiveAugmentation Q') f
      (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat)
      (projectiveAugmentation_naturality f Q Q' φ comm).symm N,
    Category.assoc, projectiveTensorToFactoryNatIso_object_naturality f Q Q' φ comm N,
    ← Category.assoc]

/-- The module factory and a supplied full unbounded model are naturally isomorphic as
bifunctors. This comparison is canonical through the actual native chosen projective lifts. -/
def moduleFactoryComparison : P.derivedTensorModules ≅ moduleDerivedTensorFactory R :=
  NatIso.ofComponents
    (fun M => P.moduleFactoryComparisonNatIso (projectiveResolution M))
    (fun {M M'} f => by
      ext N
      exact P.moduleFactoryComparisonNatIso_object_naturality f _ _ _
        (ProjectiveResolution.lift_commutes_zero f _ _) N)

/-- Simultaneous object and coefficient maps commute with the actual model-to-factory map. -/
theorem moduleFactoryComparison_mixed_naturality
    {M M' N N' : ModuleCat.{u} R} (f : M ⟶ M') (g : N ⟶ N') :
    ((P.derivedTensorModules.map f).app N ≫ (P.derivedTensorModules.obj M').map g) ≫
        (P.moduleFactoryComparison.hom.app M').app N' =
      (P.moduleFactoryComparison.hom.app M).app N ≫
        (((moduleDerivedTensorFactory R).map f).app N ≫
          ((moduleDerivedTensorFactory R).obj M').map g) := by
  rw [Category.assoc, (P.moduleFactoryComparison.hom.app M').naturality g,
    ← Category.assoc]
  have h := congrArg (fun α => α.app N) (P.moduleFactoryComparison.hom.naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h, Category.assoc]

end KFlatReplacement

end ModuleCat.DerivedTensor
