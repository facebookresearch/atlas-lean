/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.Computation

/-!
# Naturality of K-flat tensor computations

The computation comparison respects every map of coefficient modules. It also respects an
actual map between supplied K-flat presentations whenever that map commutes with their actual
augmentations. Combining these statements gives compatibility with both tensor arguments.

These laws are proved from the three actual computation-roof maps, tensor interchange, and
naturality of the replacement augmentation. No compatibility certificate is stored in the model.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.KFlatReplacement

private theorem roof_naturality
    {D : Type*} [Category* D] {A A' B B' C C' : D}
    (a : A ⟶ B) (a' : A' ⟶ B') [IsIso a] [IsIso a']
    (t : A ⟶ A') (v : B ⟶ B') (b : A ⟶ C) (b' : A' ⟶ C') (w : C ⟶ C')
    (ha : a ≫ v = t ≫ a') (hb : b ≫ w = t ≫ b') :
    v ≫ (inv a' ≫ b') = (inv a ≫ b) ≫ w := by
  apply (cancel_epi a).1
  calc
    a ≫ (v ≫ (inv a' ≫ b')) = (a ≫ v) ≫ inv a' ≫ b' := by
      simp only [Category.assoc]
    _ = (t ≫ a') ≫ inv a' ≫ b' := by rw [ha]
    _ = t ≫ b' := by simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    _ = b ≫ w := hb.symm
    _ = a ≫ ((inv a ≫ b) ≫ w) := by
      simp only [Category.assoc, IsIso.hom_inv_id_assoc]

private theorem inverse_naturality
    {D : Type*} [Category* D] {A A' B B' : D}
    (e : A ≅ B) (e' : A' ≅ B') (f : A ⟶ A') (g : B ⟶ B')
    (h : f ≫ e'.hom = e.hom ≫ g) : g ≫ e'.inv = e.inv ≫ f := by
  apply (cancel_epi e.hom).1
  calc
    e.hom ≫ (g ≫ e'.inv) = (e.hom ≫ g) ≫ e'.inv := (Category.assoc _ _ _).symm
    _ = (f ≫ e'.hom) ≫ e'.inv := by rw [← h]
    _ = f := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = e.hom ≫ (e.inv ≫ f) := by
      simp only [Iso.hom_inv_id_assoc]

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
variable (P : KFlatReplacement R)

/-- Tensor interchange makes the actual left computation-roof arrow natural in coefficients. -/
theorem replacementComparisonMap_coefficient_naturality
    {M N N' : ModuleCat.{u} R} {K : Complex R}
    (q : K ⟶ (moduleComplex (R := R)).obj M) (g : N ⟶ N') :
    P.replacementComparisonMap q N ≫
        (P.moduleReplacement.obj M ◁ P.moduleReplacement.map g) =
      (P.replacement.obj K ◁ P.moduleReplacement.map g) ≫
        P.replacementComparisonMap q N' := by
  dsimp only [replacementComparisonMap]
  exact (whisker_exchange _ _).symm

/-- The actual augmentation arrow in the roof is natural in coefficient modules. -/
theorem replacementAugmentationMap_coefficient_naturality
    (K : Complex R) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    P.replacementAugmentationMap K N ≫ (K ◁ P.moduleReplacement.map g) =
      (P.replacement.obj K ◁ P.moduleReplacement.map g) ≫
        P.replacementAugmentationMap K N' := by
  dsimp only [replacementAugmentationMap]
  exact (whisker_exchange _ _).symm

/-- Tensoring the model's actual coefficient augmentation respects coefficient maps. -/
theorem coefficientAugmentationMap_naturality
    (K : Complex R) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    P.coefficientAugmentationMap K N ≫ (K ◁ (moduleComplex (R := R)).map g) =
      (K ◁ P.moduleReplacement.map g) ≫ P.coefficientAugmentationMap K N' := by
  dsimp only [coefficientAugmentationMap]
  simpa only [whiskerLeft_comp] using
    (congrArg (fun t => K ◁ t) (P.moduleAugmentation.naturality g)).symm

/-- The composite actual augmentation route in the computation roof is natural in coefficients. -/
theorem augmentationRoute_coefficient_naturality
    (K : Complex R) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    (P.replacementAugmentationMap K N ≫ P.coefficientAugmentationMap K N) ≫
        (K ◁ (moduleComplex (R := R)).map g) =
      (P.replacement.obj K ◁ P.moduleReplacement.map g) ≫
        (P.replacementAugmentationMap K N' ≫ P.coefficientAugmentationMap K N') := by
  rw [Category.assoc, coefficientAugmentationMap_naturality,
    ← Category.assoc, replacementAugmentationMap_coefficient_naturality, Category.assoc]

/-- The computation comparison commutes with every coefficient-module map, without a
flatness assumption on either coefficient module. -/
theorem computationIso_coefficient_naturality
    {M N N' : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] (g : N ⟶ N') :
    (P.derivedTensorModules.obj M).map g ≫ (P.computationIso q N').hom =
      (P.computationIso q N).hom ≫
        DerivedCategory.Q.map (K ◁ (moduleComplex (R := R)).map g) := by
  have ha := congrArg DerivedCategory.Q.map
    (P.replacementComparisonMap_coefficient_naturality q g)
  have hb := congrArg DerivedCategory.Q.map
    (P.augmentationRoute_coefficient_naturality K g)
  simp only [Functor.map_comp] at ha hb
  rw [derivedTensorModules_obj_map, computationIso_hom, computationIso_hom]
  exact roof_naturality
    (DerivedCategory.Q.map (P.replacementComparisonMap q N))
    (DerivedCategory.Q.map (P.replacementComparisonMap q N'))
    (DerivedCategory.Q.map (P.replacement.obj K ◁ P.moduleReplacement.map g))
    (DerivedCategory.Q.map (P.moduleReplacement.obj M ◁ P.moduleReplacement.map g))
    (DerivedCategory.Q.map (P.replacementAugmentationMap K N) ≫
      DerivedCategory.Q.map (P.coefficientAugmentationMap K N))
    (DerivedCategory.Q.map (P.replacementAugmentationMap K N') ≫
      DerivedCategory.Q.map (P.coefficientAugmentationMap K N'))
    (DerivedCategory.Q.map (K ◁ (moduleComplex (R := R)).map g)) ha hb

/-- The inverse computation comparison is also natural in coefficient modules. -/
theorem computationIso_inv_coefficient_naturality
    {M N N' : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] (g : N ⟶ N') :
    DerivedCategory.Q.map (K ◁ (moduleComplex (R := R)).map g) ≫
        (P.computationIso q N').inv =
      (P.computationIso q N).inv ≫ (P.derivedTensorModules.obj M).map g :=
  inverse_naturality _ _ _ _ (P.computationIso_coefficient_naturality q g)

/-- A supplied actual K-flat quasi-isomorphism gives a natural isomorphism of the full
coefficient functors, not just individual object comparisons. -/
def computationNatIso {M : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] :
    P.derivedTensorModules.obj M ≅ computedCoefficientFunctor K :=
  NatIso.ofComponents (fun N => P.computationIso q N)
    (fun {N N'} g => P.computationIso_coefficient_naturality q g)

/-- Evaluation of the coefficient natural isomorphism is the constructed computation map. -/
theorem computationNatIso_hom_app {M : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] (N : ModuleCat.{u} R) :
    (P.computationNatIso q).hom.app N = (P.computationIso q N).hom := rfl

/-- An actual map of supplied presentations, compatible with their actual augmentations,
commutes with the left roof arrow after applying replacement. -/
theorem replacementComparisonMap_object_naturality
    {M M' : ModuleCat.{u} R} {K K' : Complex R}
    (q : K ⟶ (moduleComplex (R := R)).obj M)
    (q' : K' ⟶ (moduleComplex (R := R)).obj M')
    (f : M ⟶ M') (c : K ⟶ K')
    (h : q ≫ (moduleComplex (R := R)).map f = c ≫ q') (N : ModuleCat.{u} R) :
    P.replacementComparisonMap q N ≫
        (P.moduleReplacement.map f ▷ P.moduleReplacement.obj N) =
      (P.replacement.map c ▷ P.moduleReplacement.obj N) ≫
        P.replacementComparisonMap q' N := by
  have hh := congrArg P.replacement.map h
  have ht := congrArg (fun t => t ▷ P.moduleReplacement.obj N) hh
  simpa only [replacementComparisonMap, moduleReplacement, Functor.comp_map,
    Functor.map_comp, comp_whiskerRight] using ht

/-- Naturality of the actual replacement augmentation gives the object-map square in the roof. -/
theorem replacementAugmentationMap_object_naturality
    {K K' : Complex R} (c : K ⟶ K') (N : ModuleCat.{u} R) :
    P.replacementAugmentationMap K N ≫ (c ▷ P.moduleReplacement.obj N) =
      (P.replacement.map c ▷ P.moduleReplacement.obj N) ≫
        P.replacementAugmentationMap K' N := by
  dsimp only [replacementAugmentationMap]
  simpa only [comp_whiskerRight] using
    (congrArg (fun t => t ▷ P.moduleReplacement.obj N) (P.augmentation.naturality c)).symm

/-- Tensor interchange gives the last object-map square in the actual augmentation route. -/
theorem coefficientAugmentationMap_object_naturality
    {K K' : Complex R} (c : K ⟶ K') (N : ModuleCat.{u} R) :
    P.coefficientAugmentationMap K N ≫ (c ▷ (moduleComplex (R := R)).obj N) =
      (c ▷ P.moduleReplacement.obj N) ≫ P.coefficientAugmentationMap K' N := by
  dsimp only [coefficientAugmentationMap]
  exact whisker_exchange _ _

/-- The composite actual augmentation route respects a map of supplied complexes. -/
theorem augmentationRoute_object_naturality
    {K K' : Complex R} (c : K ⟶ K') (N : ModuleCat.{u} R) :
    (P.replacementAugmentationMap K N ≫ P.coefficientAugmentationMap K N) ≫
        (c ▷ (moduleComplex (R := R)).obj N) =
      (P.replacement.map c ▷ P.moduleReplacement.obj N) ≫
        (P.replacementAugmentationMap K' N ≫ P.coefficientAugmentationMap K' N) := by
  rw [Category.assoc, coefficientAugmentationMap_object_naturality,
    ← Category.assoc, replacementAugmentationMap_object_naturality, Category.assoc]

/-- The computation comparison respects an actual object map and its compatible map of
K-flat presentations. The augmentation square is a square of cochain maps, not a supplied
derived-category compatibility equation. -/
theorem computationIso_object_naturality
    {M M' : ModuleCat.{u} R} {K K' : Complex R} [IsKFlat K] [IsKFlat K']
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (q' : K' ⟶ (moduleComplex (R := R)).obj M') [QuasiIso q']
    (f : M ⟶ M') (c : K ⟶ K')
    (h : q ≫ (moduleComplex (R := R)).map f = c ≫ q') (N : ModuleCat.{u} R) :
    (P.derivedTensorModules.map f).app N ≫ (P.computationIso q' N).hom =
      (P.computationIso q N).hom ≫
        DerivedCategory.Q.map (c ▷ (moduleComplex (R := R)).obj N) := by
  have ha := congrArg DerivedCategory.Q.map
    (P.replacementComparisonMap_object_naturality q q' f c h N)
  have hb := congrArg DerivedCategory.Q.map (P.augmentationRoute_object_naturality c N)
  simp only [Functor.map_comp] at ha hb
  rw [derivedTensorModules_map_app, computationIso_hom, computationIso_hom]
  exact roof_naturality
    (DerivedCategory.Q.map (P.replacementComparisonMap q N))
    (DerivedCategory.Q.map (P.replacementComparisonMap q' N))
    (DerivedCategory.Q.map (P.replacement.map c ▷ P.moduleReplacement.obj N))
    (DerivedCategory.Q.map (P.moduleReplacement.map f ▷ P.moduleReplacement.obj N))
    (DerivedCategory.Q.map (P.replacementAugmentationMap K N) ≫
      DerivedCategory.Q.map (P.coefficientAugmentationMap K N))
    (DerivedCategory.Q.map (P.replacementAugmentationMap K' N) ≫
      DerivedCategory.Q.map (P.coefficientAugmentationMap K' N))
    (DerivedCategory.Q.map (c ▷ (moduleComplex (R := R)).obj N)) ha hb

/-- The inverse computation map respects the same actual compatible object map. -/
theorem computationIso_inv_object_naturality
    {M M' : ModuleCat.{u} R} {K K' : Complex R} [IsKFlat K] [IsKFlat K']
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (q' : K' ⟶ (moduleComplex (R := R)).obj M') [QuasiIso q']
    (f : M ⟶ M') (c : K ⟶ K')
    (h : q ≫ (moduleComplex (R := R)).map f = c ≫ q') (N : ModuleCat.{u} R) :
    DerivedCategory.Q.map (c ▷ (moduleComplex (R := R)).obj N) ≫
        (P.computationIso q' N).inv =
      (P.computationIso q N).inv ≫ (P.derivedTensorModules.map f).app N :=
  inverse_naturality _ _ _ _ (P.computationIso_object_naturality q q' f c h N)

/-- Simultaneous compatibility with an object map and a coefficient-module map is represented
by their actual tensor map, with the original factor order. -/
theorem computationIso_mixed_naturality
    {M M' N N' : ModuleCat.{u} R} {K K' : Complex R} [IsKFlat K] [IsKFlat K']
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (q' : K' ⟶ (moduleComplex (R := R)).obj M') [QuasiIso q']
    (f : M ⟶ M') (c : K ⟶ K')
    (h : q ≫ (moduleComplex (R := R)).map f = c ≫ q') (g : N ⟶ N') :
    ((P.derivedTensorModules.map f).app N ≫ (P.derivedTensorModules.obj M').map g) ≫
        (P.computationIso q' N').hom =
      (P.computationIso q N).hom ≫
        DerivedCategory.Q.map (c ⊗ₘ (moduleComplex (R := R)).map g) := by
  calc
    _ = (P.derivedTensorModules.map f).app N ≫
        ((P.computationIso q' N).hom ≫
          DerivedCategory.Q.map (K' ◁ (moduleComplex (R := R)).map g)) := by
      rw [Category.assoc, computationIso_coefficient_naturality]
    _ = ((P.computationIso q N).hom ≫
        DerivedCategory.Q.map (c ▷ (moduleComplex (R := R)).obj N)) ≫
          DerivedCategory.Q.map (K' ◁ (moduleComplex (R := R)).map g) := by
      rw [← Category.assoc, computationIso_object_naturality P q q' f c h N]
    _ = _ := by rw [Category.assoc, ← Functor.map_comp, tensorHom_def]

/-- The computation on two supplied complexes respects their actual tensor map whenever
both actual augmentation squares commute. Only the first complex in each presentation
is required to be K-flat; the coefficient complexes may be arbitrary. -/
theorem computationIsoWithCoefficientComplex_mixed_naturality
    {M M' N N' : ModuleCat.{u} R} {K K' L L' : Complex R} [IsKFlat K] [IsKFlat K']
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (q' : K' ⟶ (moduleComplex (R := R)).obj M') [QuasiIso q']
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r]
    (r' : L' ⟶ (moduleComplex (R := R)).obj N') [QuasiIso r']
    (f : M ⟶ M') (g : N ⟶ N') (c : K ⟶ K') (d : L ⟶ L')
    (hq : q ≫ (moduleComplex (R := R)).map f = c ≫ q')
    (hr : r ≫ (moduleComplex (R := R)).map g = d ≫ r') :
    ((P.derivedTensorModules.map f).app N ≫ (P.derivedTensorModules.obj M').map g) ≫
        (P.computationIsoWithCoefficientComplex q' r').hom =
      (P.computationIsoWithCoefficientComplex q r).hom ≫ DerivedCategory.Q.map (c ⊗ₘ d) := by
  have h : (c ⊗ₘ d) ≫ (K' ◁ r') =
      (K ◁ r) ≫ (c ⊗ₘ (moduleComplex (R := R)).map g) := by
    rw [← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [Category.comp_id, Category.id_comp]
    rw [← hr]
  have hQ := congrArg DerivedCategory.Q.map h
  simp only [Functor.map_comp] at hQ
  have hinv := inverse_naturality
    (asIso (DerivedCategory.Q.map (K ◁ r)))
    (asIso (DerivedCategory.Q.map (K' ◁ r')))
    (DerivedCategory.Q.map (c ⊗ₘ d))
    (DerivedCategory.Q.map (c ⊗ₘ (moduleComplex (R := R)).map g)) hQ
  change _ ≫ ((P.computationIso q' N').hom ≫ inv (DerivedCategory.Q.map (K' ◁ r'))) =
    ((P.computationIso q N).hom ≫ inv (DerivedCategory.Q.map (K ◁ r))) ≫ _
  rw [← Category.assoc, computationIso_mixed_naturality P q q' f c hq g,
    Category.assoc, hinv, ← Category.assoc]

/-- A compatible change of K-flat presentation tensors to a quasi-isomorphism with every
module in degree zero, including nonflat modules. This conclusion is derived from the actual
computation maps and native reflection of quasi-isomorphisms by Q. -/
theorem presentationComparison_tensor_quasiIso
    {M : ModuleCat.{u} R} {K K' : Complex R} [IsKFlat K] [IsKFlat K']
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (q' : K' ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q']
    (c : K ⟶ K') (h : c ≫ q' = q) (N : ModuleCat.{u} R) :
    QuasiIso (c ▷ (moduleComplex (R := R)).obj N) := by
  have hh := P.computationIso_object_naturality q q' (𝟙 M) c
    (by simpa only [Functor.map_id, Category.comp_id] using h.symm) N
  have he : (P.computationIso q N).hom ≫
      DerivedCategory.Q.map (c ▷ (moduleComplex (R := R)).obj N) =
      (P.computationIso q' N).hom := by
    simpa only [Functor.map_id, NatTrans.id_app, Category.id_comp] using hh.symm
  haveI : IsIso ((P.computationIso q N).hom ≫
      DerivedCategory.Q.map (c ▷ (moduleComplex (R := R)).obj N)) := by
    rw [he]
    infer_instance
  haveI : IsIso (DerivedCategory.Q.map (c ▷ (moduleComplex (R := R)).obj N)) :=
    IsIso.of_isIso_comp_left (P.computationIso q N).hom _
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _).mp inferInstance

/-- The localized actual comparison of compatible presentations equals the isomorphism
obtained by composing their constructed computations. -/
theorem presentationComparison_Q_map
    {M : ModuleCat.{u} R} {K K' : Complex R} [IsKFlat K] [IsKFlat K']
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (q' : K' ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q']
    (c : K ⟶ K') (h : c ≫ q' = q) (N : ModuleCat.{u} R) :
    DerivedCategory.Q.map (c ▷ (moduleComplex (R := R)).obj N) =
      (P.computationIso q N).inv ≫ (P.computationIso q' N).hom := by
  have hh := P.computationIso_object_naturality q q' (𝟙 M) c
    (by simpa only [Functor.map_id, Category.comp_id] using h.symm) N
  apply (cancel_epi (P.computationIso q N).hom).1
  simpa only [Functor.map_id, NatTrans.id_app, Category.id_comp,
    Iso.hom_inv_id_assoc] using hh.symm

/-- The right-hand computation roof is natural in arbitrary first-argument module maps. -/
theorem rightReplacementComparisonMap_object_naturality
    {N M M' : ModuleCat.{u} R} {L : Complex R}
    (r : L ⟶ (moduleComplex (R := R)).obj N) (f : M ⟶ M') :
    P.rightReplacementComparisonMap r M ≫
        (P.moduleReplacement.map f ▷ P.moduleReplacement.obj N) =
      (P.moduleReplacement.map f ▷ P.replacement.obj L) ≫
        P.rightReplacementComparisonMap r M' := by
  dsimp only [rightReplacementComparisonMap]
  exact whisker_exchange _ _

/-- Tensor interchange makes the middle right-hand roof arrow natural in module maps. -/
theorem rightReplacementAugmentationMap_object_naturality
    (L : Complex R) {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    P.rightReplacementAugmentationMap L M ≫ (P.moduleReplacement.map f ▷ L) =
      (P.moduleReplacement.map f ▷ P.replacement.obj L) ≫
        P.rightReplacementAugmentationMap L M' := by
  dsimp only [rightReplacementAugmentationMap]
  exact whisker_exchange _ _

/-- The first-argument augmentation in a right-hand computation is natural in module maps. -/
theorem objectAugmentationMap_naturality
    (L : Complex R) {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    P.objectAugmentationMap L M ≫ ((moduleComplex (R := R)).map f ▷ L) =
      (P.moduleReplacement.map f ▷ L) ≫ P.objectAugmentationMap L M' := by
  dsimp only [objectAugmentationMap]
  simpa only [comp_whiskerRight] using
    (congrArg (fun t => t ▷ L) (P.moduleAugmentation.naturality f)).symm

/-- The actual right-hand augmentation route respects first-argument module maps. -/
theorem rightAugmentationRoute_object_naturality
    (L : Complex R) {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (P.rightReplacementAugmentationMap L M ≫ P.objectAugmentationMap L M) ≫
        ((moduleComplex (R := R)).map f ▷ L) =
      (P.moduleReplacement.map f ▷ P.replacement.obj L) ≫
        (P.rightReplacementAugmentationMap L M' ≫ P.objectAugmentationMap L M') := by
  rw [Category.assoc, objectAugmentationMap_naturality,
    ← Category.assoc, rightReplacementAugmentationMap_object_naturality, Category.assoc]

/-- A supplied K-flat presentation in the second argument computes naturally in every
first-argument module map. No flatness of those modules is required. -/
theorem rightComputationIso_object_naturality
    {N M M' : ModuleCat.{u} R} {L : Complex R} [IsKFlat L]
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r] (f : M ⟶ M') :
    (P.derivedTensorModules.map f).app N ≫ (P.rightComputationIso r M').hom =
      (P.rightComputationIso r M).hom ≫
        DerivedCategory.Q.map ((moduleComplex (R := R)).map f ▷ L) := by
  have ha := congrArg DerivedCategory.Q.map
    (P.rightReplacementComparisonMap_object_naturality r f)
  have hb := congrArg DerivedCategory.Q.map (P.rightAugmentationRoute_object_naturality L f)
  simp only [Functor.map_comp] at ha hb
  change DerivedCategory.Q.map (P.moduleReplacement.map f ▷ P.moduleReplacement.obj N) ≫
      (inv (DerivedCategory.Q.map (P.rightReplacementComparisonMap r M')) ≫
        (DerivedCategory.Q.map (P.rightReplacementAugmentationMap L M') ≫
          DerivedCategory.Q.map (P.objectAugmentationMap L M'))) = _
  exact roof_naturality
    (DerivedCategory.Q.map (P.rightReplacementComparisonMap r M))
    (DerivedCategory.Q.map (P.rightReplacementComparisonMap r M'))
    (DerivedCategory.Q.map (P.moduleReplacement.map f ▷ P.replacement.obj L))
    (DerivedCategory.Q.map (P.moduleReplacement.map f ▷ P.moduleReplacement.obj N))
    (DerivedCategory.Q.map (P.rightReplacementAugmentationMap L M) ≫
      DerivedCategory.Q.map (P.objectAugmentationMap L M))
    (DerivedCategory.Q.map (P.rightReplacementAugmentationMap L M') ≫
      DerivedCategory.Q.map (P.objectAugmentationMap L M'))
    (DerivedCategory.Q.map ((moduleComplex (R := R)).map f ▷ L)) ha hb

/-- The actual first-argument functor represented by tensoring module complexes with L. -/
abbrev rightComputedObjectFunctor (L : Complex R) :
    ModuleCat.{u} R ⥤ DerivedCategory (ModuleCat.{u} R) :=
  moduleComplex (R := R) ⋙ (curriedTensor (Complex R)).flip.obj L ⋙ DerivedCategory.Q

/-- The right-hand computation is a natural isomorphism of full first-argument functors. -/
def rightComputationNatIso {N : ModuleCat.{u} R} {L : Complex R} [IsKFlat L]
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r] :
    P.derivedTensorModules.flip.obj N ≅ rightComputedObjectFunctor L :=
  NatIso.ofComponents (fun M => P.rightComputationIso r M)
    (fun {M M'} f => P.rightComputationIso_object_naturality r f)

/-- The right-hand computation roof respects an actual compatible map of its supplied
second-argument presentations. -/
theorem rightReplacementComparisonMap_coefficient_naturality
    {N N' : ModuleCat.{u} R} {L L' : Complex R}
    (r : L ⟶ (moduleComplex (R := R)).obj N)
    (r' : L' ⟶ (moduleComplex (R := R)).obj N')
    (g : N ⟶ N') (d : L ⟶ L')
    (h : r ≫ (moduleComplex (R := R)).map g = d ≫ r') (M : ModuleCat.{u} R) :
    P.rightReplacementComparisonMap r M ≫
        (P.moduleReplacement.obj M ◁ P.moduleReplacement.map g) =
      (P.moduleReplacement.obj M ◁ P.replacement.map d) ≫
        P.rightReplacementComparisonMap r' M := by
  have hh := congrArg P.replacement.map h
  have ht := congrArg (fun t => P.moduleReplacement.obj M ◁ t) hh
  simpa only [rightReplacementComparisonMap, moduleReplacement, Functor.comp_map,
    Functor.map_comp, whiskerLeft_comp] using ht

/-- The actual augmentation of a supplied second complex respects its actual map. -/
theorem rightReplacementAugmentationMap_coefficient_naturality
    {L L' : Complex R} (d : L ⟶ L') (M : ModuleCat.{u} R) :
    P.rightReplacementAugmentationMap L M ≫ (P.moduleReplacement.obj M ◁ d) =
      (P.moduleReplacement.obj M ◁ P.replacement.map d) ≫
        P.rightReplacementAugmentationMap L' M := by
  dsimp only [rightReplacementAugmentationMap]
  simpa only [whiskerLeft_comp] using
    (congrArg (fun t => P.moduleReplacement.obj M ◁ t) (P.augmentation.naturality d)).symm

/-- Tensor interchange gives the last square for a map of supplied second complexes. -/
theorem objectAugmentationMap_coefficient_naturality
    {L L' : Complex R} (d : L ⟶ L') (M : ModuleCat.{u} R) :
    P.objectAugmentationMap L M ≫ ((moduleComplex (R := R)).obj M ◁ d) =
      (P.moduleReplacement.obj M ◁ d) ≫ P.objectAugmentationMap L' M := by
  dsimp only [objectAugmentationMap]
  exact (whisker_exchange _ _).symm

/-- The right-hand augmentation route respects an actual map of second complexes. -/
theorem rightAugmentationRoute_coefficient_naturality
    {L L' : Complex R} (d : L ⟶ L') (M : ModuleCat.{u} R) :
    (P.rightReplacementAugmentationMap L M ≫ P.objectAugmentationMap L M) ≫
        ((moduleComplex (R := R)).obj M ◁ d) =
      (P.moduleReplacement.obj M ◁ P.replacement.map d) ≫
        (P.rightReplacementAugmentationMap L' M ≫ P.objectAugmentationMap L' M) := by
  rw [Category.assoc, objectAugmentationMap_coefficient_naturality,
    ← Category.assoc, rightReplacementAugmentationMap_coefficient_naturality, Category.assoc]

/-- Right-hand computation respects an actual coefficient map and its compatible map
of K-flat presentations. The compatibility input is a cochain augmentation square. -/
theorem rightComputationIso_coefficient_naturality
    {N N' : ModuleCat.{u} R} {L L' : Complex R} [IsKFlat L] [IsKFlat L']
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r]
    (r' : L' ⟶ (moduleComplex (R := R)).obj N') [QuasiIso r']
    (g : N ⟶ N') (d : L ⟶ L')
    (h : r ≫ (moduleComplex (R := R)).map g = d ≫ r') (M : ModuleCat.{u} R) :
    (P.derivedTensorModules.obj M).map g ≫ (P.rightComputationIso r' M).hom =
      (P.rightComputationIso r M).hom ≫
        DerivedCategory.Q.map ((moduleComplex (R := R)).obj M ◁ d) := by
  have ha := congrArg DerivedCategory.Q.map
    (P.rightReplacementComparisonMap_coefficient_naturality r r' g d h M)
  have hb := congrArg DerivedCategory.Q.map (P.rightAugmentationRoute_coefficient_naturality d M)
  simp only [Functor.map_comp] at ha hb
  change DerivedCategory.Q.map (P.moduleReplacement.obj M ◁ P.moduleReplacement.map g) ≫
      (inv (DerivedCategory.Q.map (P.rightReplacementComparisonMap r' M)) ≫
        (DerivedCategory.Q.map (P.rightReplacementAugmentationMap L' M) ≫
          DerivedCategory.Q.map (P.objectAugmentationMap L' M))) = _
  exact roof_naturality
    (DerivedCategory.Q.map (P.rightReplacementComparisonMap r M))
    (DerivedCategory.Q.map (P.rightReplacementComparisonMap r' M))
    (DerivedCategory.Q.map (P.moduleReplacement.obj M ◁ P.replacement.map d))
    (DerivedCategory.Q.map (P.moduleReplacement.obj M ◁ P.moduleReplacement.map g))
    (DerivedCategory.Q.map (P.rightReplacementAugmentationMap L M) ≫
      DerivedCategory.Q.map (P.objectAugmentationMap L M))
    (DerivedCategory.Q.map (P.rightReplacementAugmentationMap L' M) ≫
      DerivedCategory.Q.map (P.objectAugmentationMap L' M))
    (DerivedCategory.Q.map ((moduleComplex (R := R)).obj M ◁ d)) ha hb

end ModuleCat.DerivedTensor.KFlatReplacement
