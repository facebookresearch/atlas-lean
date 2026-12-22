/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.Model

/-!
# Computing a tensor model from a supplied K-flat quasi-isomorphism

Let P be actual functorial K-flat replacement data. If q : K → M[0] is a quasi-isomorphism
and K is K-flat, the tensor model on M,N is computed by the native total complex K ⊗ N[0].

The comparison is constructed by the roof
P(M[0]) ⊗ P(N[0]) ← P(K) ⊗ P(N[0]) → K ⊗ P(N[0]) → K ⊗ N[0].
Every arrow is proved to be a quasi-isomorphism from the supplied augmentation, q, and
K-flatness. No comparison isomorphism is supplied as an input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.KFlatReplacement

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
variable (P : KFlatReplacement R)

/-- Apply the replacement functor to q and tensor its actual map with the coefficient
replacement. This is the left arrow of the computation roof. -/
def replacementComparisonMap {M : ModuleCat.{u} R} {K : Complex R}
    (q : K ⟶ (moduleComplex (R := R)).obj M) (N : ModuleCat.{u} R) :
    P.replacement.obj K ⊗ P.moduleReplacement.obj N ⟶
      P.moduleReplacement.obj M ⊗ P.moduleReplacement.obj N :=
  P.replacement.map q ▷ P.moduleReplacement.obj N

/-- Tensor the actual replacement augmentation of K with the coefficient replacement. -/
def replacementAugmentationMap (K : Complex R) (N : ModuleCat.{u} R) :
    P.replacement.obj K ⊗ P.moduleReplacement.obj N ⟶
      K ⊗ P.moduleReplacement.obj N :=
  P.augmentation.app K ▷ P.moduleReplacement.obj N

/-- Tensor K with the actual augmentation of the coefficient module's replacement. -/
def coefficientAugmentationMap (K : Complex R) (N : ModuleCat.{u} R) :
    K ⊗ P.moduleReplacement.obj N ⟶ K ⊗ (moduleComplex (R := R)).obj N :=
  K ◁ P.moduleAugmentation.app N

instance replacementComparisonMap_quasiIso {M : ModuleCat.{u} R} {K : Complex R}
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] (N : ModuleCat.{u} R) :
    QuasiIso (P.replacementComparisonMap q N) := by
  dsimp only [replacementComparisonMap]
  infer_instance

instance replacementAugmentationMap_quasiIso (K : Complex R) (N : ModuleCat.{u} R) :
    QuasiIso (P.replacementAugmentationMap K N) := by
  dsimp only [replacementAugmentationMap]
  infer_instance

instance coefficientAugmentationMap_quasiIso (K : Complex R) [IsKFlat K]
    (N : ModuleCat.{u} R) : QuasiIso (P.coefficientAugmentationMap K N) := by
  dsimp only [coefficientAugmentationMap]
  infer_instance

/-- Compute the tensor model on M,N from an actual K-flat complex K and an actual
quasi-isomorphism q : K → M[0]. The target is the native tensor total complex, localized
by DerivedCategory.Q; the coefficient module N is arbitrary. -/
def computationIso {M : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] (N : ModuleCat.{u} R) :
    (P.derivedTensorModules.obj M).obj N ≅
      DerivedCategory.Q.obj (K ⊗ (moduleComplex (R := R)).obj N) :=
  (asIso (DerivedCategory.Q.map (P.replacementComparisonMap q N))).symm ≪≫
    asIso (DerivedCategory.Q.map (P.replacementAugmentationMap K N)) ≪≫
    asIso (DerivedCategory.Q.map (P.coefficientAugmentationMap K N))

/-- The forward computation map is the inverse of the actual left roof arrow followed by
the two actual augmentation arrows. -/
theorem computationIso_hom {M : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] (N : ModuleCat.{u} R) :
    (P.computationIso q N).hom =
      inv (DerivedCategory.Q.map (P.replacementComparisonMap q N)) ≫
        DerivedCategory.Q.map (P.replacementAugmentationMap K N) ≫
        DerivedCategory.Q.map (P.coefficientAugmentationMap K N) := rfl

/-- Precomposing the constructed comparison with the actual left roof arrow gives the
actual augmentation route. This characterizes the computation map without choosing an
inverse outside the native derived localization. -/
theorem replacementComparisonMap_comp_computationIso_hom
    {M : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] (N : ModuleCat.{u} R) :
    DerivedCategory.Q.map (P.replacementComparisonMap q N) ≫ (P.computationIso q N).hom =
      DerivedCategory.Q.map (P.replacementAugmentationMap K N) ≫
        DerivedCategory.Q.map (P.coefficientAugmentationMap K N) := by
  rw [computationIso_hom]
  simp only [IsIso.hom_inv_id_assoc]

/-- On the model's own actual presentation, its computation map is the actual coefficient
augmentation. Naturality of the replacement augmentation identifies the first two roof maps
after localization. -/
theorem computationIso_moduleAugmentation_hom (M N : ModuleCat.{u} R) :
    (P.computationIso (P.moduleAugmentation.app M) N).hom =
      DerivedCategory.Q.map (P.coefficientAugmentationMap (P.moduleReplacement.obj M) N) := by
  have h : DerivedCategory.Q.map
      (P.replacementComparisonMap (P.moduleAugmentation.app M) N) =
      DerivedCategory.Q.map (P.replacementAugmentationMap (P.moduleReplacement.obj M) N) := by
    apply (cancel_mono
      (DerivedCategory.Q.map (P.moduleAugmentation.app M ▷ P.moduleReplacement.obj N))).1
    have hh := congrArg (fun f => DerivedCategory.Q.map (f ▷ P.moduleReplacement.obj N))
      (P.augmentation.naturality (P.moduleAugmentation.app M))
    simpa only [replacementComparisonMap, replacementAugmentationMap,
      comp_whiskerRight, Functor.map_comp] using hh
  rw [computationIso_hom, h]
  simp only [IsIso.inv_hom_id_assoc]

/-- The inverse computation map returns the augmentation route to its actual replacement
roof arrow. -/
theorem augmentationRoute_comp_computationIso_inv
    {M : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] (N : ModuleCat.{u} R) :
    (DerivedCategory.Q.map (P.replacementAugmentationMap K N) ≫
      DerivedCategory.Q.map (P.coefficientAugmentationMap K N)) ≫
        (P.computationIso q N).inv =
      DerivedCategory.Q.map (P.replacementComparisonMap q N) := by
  rw [← replacementComparisonMap_comp_computationIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Once K is K-flat, the coefficient module may itself be represented by any actual
quasi-isomorphic cochain complex L. No K-flatness or projectivity of L is required. -/
def computationIsoWithCoefficientComplex
    {M N : ModuleCat.{u} R} {K L : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r] :
    (P.derivedTensorModules.obj M).obj N ≅ DerivedCategory.Q.obj (K ⊗ L) :=
  P.computationIso q N ≪≫ (asIso (DerivedCategory.Q.map (K ◁ r))).symm

/-- The represented coefficient augmentation recovers the computation on N[0]. -/
theorem computationIsoWithCoefficientComplex_hom_comp
    {M N : ModuleCat.{u} R} {K L : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r] :
    (P.computationIsoWithCoefficientComplex q r).hom ≫ DerivedCategory.Q.map (K ◁ r) =
      (P.computationIso q N).hom := by
  simp [computationIsoWithCoefficientComplex, Category.assoc]

/-- The coefficient functor represented by a supplied complex K,
with coefficients in degree zero. -/
abbrev computedCoefficientFunctor (K : Complex R) :
    ModuleCat.{u} R ⥤ DerivedCategory (ModuleCat.{u} R) :=
  moduleComplex (R := R) ⋙ (curriedTensor (Complex R)).obj K ⋙ DerivedCategory.Q

/-- Apply replacement to the supplied second-argument quasi-isomorphism and tensor on its
left with the first module's replacement. -/
def rightReplacementComparisonMap {N : ModuleCat.{u} R} {L : Complex R}
    (r : L ⟶ (moduleComplex (R := R)).obj N) (M : ModuleCat.{u} R) :
    P.moduleReplacement.obj M ⊗ P.replacement.obj L ⟶
      P.moduleReplacement.obj M ⊗ P.moduleReplacement.obj N :=
  P.moduleReplacement.obj M ◁ P.replacement.map r

/-- The actual second-argument augmentation used in the right-hand computation roof. -/
def rightReplacementAugmentationMap (L : Complex R) (M : ModuleCat.{u} R) :
    P.moduleReplacement.obj M ⊗ P.replacement.obj L ⟶
      P.moduleReplacement.obj M ⊗ L :=
  P.moduleReplacement.obj M ◁ P.augmentation.app L

/-- The actual first-argument augmentation, tensoring with the supplied second complex. -/
def objectAugmentationMap (L : Complex R) (M : ModuleCat.{u} R) :
    P.moduleReplacement.obj M ⊗ L ⟶ (moduleComplex (R := R)).obj M ⊗ L :=
  P.moduleAugmentation.app M ▷ L

instance rightReplacementComparisonMap_quasiIso {N : ModuleCat.{u} R} {L : Complex R}
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r] (M : ModuleCat.{u} R) :
    QuasiIso (P.rightReplacementComparisonMap r M) := by
  dsimp only [rightReplacementComparisonMap]
  infer_instance

instance rightReplacementAugmentationMap_quasiIso (L : Complex R) (M : ModuleCat.{u} R) :
    QuasiIso (P.rightReplacementAugmentationMap L M) := by
  dsimp only [rightReplacementAugmentationMap]
  infer_instance

instance objectAugmentationMap_quasiIso (L : Complex R) [IsKFlat L] (M : ModuleCat.{u} R) :
    QuasiIso (P.objectAugmentationMap L M) := by
  dsimp only [objectAugmentationMap]
  infer_instance

/-- A supplied K-flat quasi-isomorphism in the second argument computes the same model by
M[0] ⊗ L. No flatness of the first module M is assumed. -/
def rightComputationIso {N : ModuleCat.{u} R} {L : Complex R} [IsKFlat L]
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r] (M : ModuleCat.{u} R) :
    (P.derivedTensorModules.obj M).obj N ≅
      DerivedCategory.Q.obj ((moduleComplex (R := R)).obj M ⊗ L) :=
  (asIso (DerivedCategory.Q.map (P.rightReplacementComparisonMap r M))).symm ≪≫
    asIso (DerivedCategory.Q.map (P.rightReplacementAugmentationMap L M)) ≪≫
    asIso (DerivedCategory.Q.map (P.objectAugmentationMap L M))

/-- The right-hand computation is characterized by its actual augmentation route. -/
theorem rightReplacementComparisonMap_comp_rightComputationIso_hom
    {N : ModuleCat.{u} R} {L : Complex R} [IsKFlat L]
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r] (M : ModuleCat.{u} R) :
    DerivedCategory.Q.map (P.rightReplacementComparisonMap r M) ≫
        (P.rightComputationIso r M).hom =
      DerivedCategory.Q.map (P.rightReplacementAugmentationMap L M) ≫
        DerivedCategory.Q.map (P.objectAugmentationMap L M) := by
  simp [rightComputationIso, Category.assoc]

end ModuleCat.DerivedTensor.KFlatReplacement
