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

/-- Changing actual replacement model commutes with computation by any supplied actual
K-flat quasi-isomorphism. The equality follows from the two actual augmentation roof squares. -/
theorem modelComparisonIso_comp_computationIso
    {M : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] (N : ModuleCat.{u} R) :
    (P.modelComparisonIso T M N).hom ≫ (T.computationIso q N).hom =
      (P.computationIso q N).hom := by
  let q₀ : T.replacement.obj K ⟶ (moduleComplex (R := R)).obj M :=
    T.replacement.map q ≫ T.moduleAugmentation.app M
  haveI : QuasiIso q₀ := by dsimp only [q₀]; infer_instance
  have ha : (P.modelComparisonIso T M N).hom =
      (P.computationIsoWithCoefficientComplex q₀ (T.moduleAugmentation.app N)).hom ≫
        DerivedCategory.Q.map (T.replacement.map q ▷ T.moduleReplacement.obj N) := by
    have h := P.computationIsoWithCoefficientComplex_mixed_naturality
      q₀ (T.moduleAugmentation.app M)
      (T.moduleAugmentation.app N) (T.moduleAugmentation.app N)
      (𝟙 M) (𝟙 N) (T.replacement.map q) (𝟙 (T.moduleReplacement.obj N))
      (by simp only [Functor.map_id, Category.comp_id, q₀])
      (by simp only [Functor.map_id, Category.comp_id, Category.id_comp])
    simpa only [Functor.map_id, NatTrans.id_app, Category.id_comp,
      modelComparisonIso, tensorHom_id] using h
  have hb : (P.computationIsoWithCoefficientComplex q (T.moduleAugmentation.app N)).hom =
      (P.computationIsoWithCoefficientComplex q₀ (T.moduleAugmentation.app N)).hom ≫
        DerivedCategory.Q.map (T.augmentation.app K ▷ T.moduleReplacement.obj N) := by
    have h := P.computationIsoWithCoefficientComplex_mixed_naturality
      q₀ q (T.moduleAugmentation.app N) (T.moduleAugmentation.app N)
      (𝟙 M) (𝟙 N) (T.augmentation.app K) (𝟙 (T.moduleReplacement.obj N))
      (by
        simpa only [Functor.map_id, Category.comp_id, q₀] using T.augmentation.naturality q)
      (by simp only [Functor.map_id, Category.comp_id, Category.id_comp])
    simpa only [Functor.map_id, NatTrans.id_app, Category.id_comp, tensorHom_id] using h
  rw [computationIso_hom, ha]
  simp only [replacementComparisonMap, replacementAugmentationMap,
    coefficientAugmentationMap, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Category.assoc, ← hb]
  exact P.computationIsoWithCoefficientComplex_hom_comp q (T.moduleAugmentation.app N)

/-- The same model-comparison compatibility holds with an actual coefficient-complex
quasi-isomorphism, without a coherence input. -/
theorem modelComparisonIso_comp_computationIsoWithCoefficientComplex
    {M N : ModuleCat.{u} R} {K L : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r] :
    (P.modelComparisonIso T M N).hom ≫
        (T.computationIsoWithCoefficientComplex q r).hom =
      (P.computationIsoWithCoefficientComplex q r).hom := by
  change (P.modelComparisonIso T M N).hom ≫
      ((T.computationIso q N).hom ≫ inv (DerivedCategory.Q.map (K ◁ r))) =
    (P.computationIso q N).hom ≫ inv (DerivedCategory.Q.map (K ◁ r))
  rw [← Category.assoc, modelComparisonIso_comp_computationIso]

/-- Canonical comparisons of actual models are transitive, earned from their actual
computation roof characterization. -/
theorem modelComparisonIso_trans_hom (U : KFlatReplacement R) (M N : ModuleCat.{u} R) :
    (P.modelComparisonIso T M N).hom ≫ (T.modelComparisonIso U M N).hom =
      (P.modelComparisonIso U M N).hom :=
  P.modelComparisonIso_comp_computationIsoWithCoefficientComplex T
    (U.moduleAugmentation.app M) (U.moduleAugmentation.app N)

/-- Model independence is coherent as a natural isomorphism: two successive actual model
comparisons equal the direct one. -/
theorem modelComparisonNatIso_trans (U : KFlatReplacement R) :
    P.modelComparisonNatIso T ≪≫ T.modelComparisonNatIso U = P.modelComparisonNatIso U := by
  apply Iso.ext
  ext M N
  exact P.modelComparisonIso_trans_hom T U M N

/-- Reversing a model comparison is its actual inverse; this follows from transitivity
and the earned reflexive comparison. -/
theorem modelComparisonNatIso_symm :
    (P.modelComparisonNatIso T).symm = T.modelComparisonNatIso P := by
  apply Iso.ext
  ext M N
  apply (cancel_epi (P.modelComparisonIso T M N).hom).1
  have h := P.modelComparisonIso_trans_hom T P M N
  rw [modelComparisonIso_refl_hom] at h
  simpa only [Iso.hom_inv_id] using h.symm

end ModuleCat.DerivedTensor.KFlatReplacement
