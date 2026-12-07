/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.Naturality

/-!
# Independence of actual K-flat replacement models

Two actual functorial K-flat replacement models give naturally isomorphic tensor bifunctors
on modules. The comparison uses the second model's actual augmentations as the supplied
K-flat presentations for the first model's computation theorem.

No comparison between the replacement functors, and no resulting derived tensor isomorphism,
is supplied as data. Naturality follows from the actual augmentation squares in the second model.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.KFlatReplacement

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
variable (P T : KFlatReplacement R)

/-- Compute the first model by the second model's actual K-flat module presentations. -/
def modelComparisonIso (M N : ModuleCat.{u} R) :
    (P.derivedTensorModules.obj M).obj N ≅ (T.derivedTensorModules.obj M).obj N :=
  P.computationIsoWithCoefficientComplex
    (T.moduleAugmentation.app M) (T.moduleAugmentation.app N)

/-- The model comparison respects every coefficient-module map. -/
theorem modelComparisonIso_coefficient_naturality
    (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    (P.derivedTensorModules.obj M).map g ≫ (P.modelComparisonIso T M N').hom =
      (P.modelComparisonIso T M N).hom ≫ (T.derivedTensorModules.obj M).map g := by
  have h := P.computationIsoWithCoefficientComplex_mixed_naturality
    (T.moduleAugmentation.app M) (T.moduleAugmentation.app M)
    (T.moduleAugmentation.app N) (T.moduleAugmentation.app N')
    (𝟙 M) g (𝟙 (T.moduleReplacement.obj M)) (T.moduleReplacement.map g)
    (by simp only [Functor.map_id, Category.comp_id, Category.id_comp])
    (T.moduleAugmentation.naturality g).symm
  simpa only [Functor.map_id, NatTrans.id_app, Category.id_comp, modelComparisonIso,
    id_tensorHom, derivedTensorModules_obj_map] using h

/-- The model comparison respects every map in the first module argument. -/
theorem modelComparisonIso_object_naturality
    {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    (P.derivedTensorModules.map f).app N ≫ (P.modelComparisonIso T M' N).hom =
      (P.modelComparisonIso T M N).hom ≫ (T.derivedTensorModules.map f).app N := by
  have h := P.computationIsoWithCoefficientComplex_mixed_naturality
    (T.moduleAugmentation.app M) (T.moduleAugmentation.app M')
    (T.moduleAugmentation.app N) (T.moduleAugmentation.app N)
    f (𝟙 N) (T.moduleReplacement.map f) (𝟙 (T.moduleReplacement.obj N))
    (T.moduleAugmentation.naturality f).symm
    (by simp only [Functor.map_id, Category.comp_id, Category.id_comp])
  simpa only [Functor.map_id, Category.comp_id, modelComparisonIso,
    tensorHom_id, derivedTensorModules_map_app] using h

/-- The full coefficient functors obtained from the two models are naturally isomorphic. -/
def modelComparisonCoefficientIso (M : ModuleCat.{u} R) :
    P.derivedTensorModules.obj M ≅ T.derivedTensorModules.obj M :=
  NatIso.ofComponents (fun N => P.modelComparisonIso T M N)
    (fun {N N'} g => P.modelComparisonIso_coefficient_naturality T M g)

/-- The model comparison is a natural isomorphism of the complete curried module tensor
bifunctors. It is constructed from the models' actual quasi-isomorphisms. -/
def modelComparisonNatIso : P.derivedTensorModules ≅ T.derivedTensorModules :=
  NatIso.ofComponents (fun M => P.modelComparisonCoefficientIso T M)
    (fun {M M'} f => by
      ext N
      exact P.modelComparisonIso_object_naturality T f N)

/-- Evaluation of the full natural isomorphism is the actual computed comparison map. -/
theorem modelComparisonNatIso_hom_app (M N : ModuleCat.{u} R) :
    ((P.modelComparisonNatIso T).hom.app M).app N =
      (P.modelComparisonIso T M N).hom := rfl

/-- The inverse natural model comparison has the corresponding actual inverse component. -/
theorem modelComparisonNatIso_inv_app (M N : ModuleCat.{u} R) :
    ((P.modelComparisonNatIso T).inv.app M).app N =
      (P.modelComparisonIso T M N).inv := rfl

/-- Comparing a model with itself gives the identity on each actual tensor value. -/
theorem modelComparisonIso_refl_hom (M N : ModuleCat.{u} R) :
    (P.modelComparisonIso P M N).hom = 𝟙 ((P.derivedTensorModules.obj M).obj N) := by
  change (P.computationIso (P.moduleAugmentation.app M) N).hom ≫
      inv (DerivedCategory.Q.map
        (P.moduleReplacement.obj M ◁ P.moduleAugmentation.app N)) = _
  rw [computationIso_moduleAugmentation_hom]
  dsimp only [coefficientAugmentationMap]
  exact IsIso.hom_inv_id _

/-- The natural model comparison is reflexive, with no additional coherence input. -/
theorem modelComparisonNatIso_refl :
    P.modelComparisonNatIso P = Iso.refl P.derivedTensorModules := by
  apply Iso.ext
  ext M N
  exact P.modelComparisonIso_refl_hom M N

end ModuleCat.DerivedTensor.KFlatReplacement
