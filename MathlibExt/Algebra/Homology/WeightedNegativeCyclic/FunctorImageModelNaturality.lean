/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageCoefficientNaturality

/-!
# Original mixed-map naturality of mapped-column completion

Actual normalized maps of the original mixed models preserve the native
finite-column tower after coefficient change. The mapped full-product,
strict-limit and holim comparisons retain the same original complex map.
This is naturality in the mixed model as well as in the coefficient functor.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe uR uD vD

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageModelNaturality

variable {R : Type uR} [CommRing R]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  (Φ : ModuleCat.{uR} R ⥤ D) [Φ.Additive]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [PreservesLimitsOfShape (Discrete ℕ) Φ] [PreservesLimitsOfShape ℕᵒᵖ Φ]
  {G H : GradedMixed R} {p : ℤ} (M : NegativeCyclicModel G p) (N : NegativeCyclicModel H p)
  (f : MixedMap G H) (g : M.complex ⟶ N.complex) (hg : IsNegativeCyclicMap f p M N g)

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)
local notation "a" => ColumnTower.map M N f g hg

/-- The actual original model map induces the native map of coefficient
images of the complete finite-column towers. -/
def map : FunctorImageCompletion.holim Φ M ⟶ FunctorImageCompletion.holim Φ N :=
  CochainComplex.sequentialHomotopyLimitMap (Functor.whiskerRight a F)

/-- The actual full-product comparison preserves the original normalized
mixed/coefficient complex map after functor change. -/
@[reassoc]
theorem comparison_naturality :
    FunctorImageCompletion.comparison Φ M ≫ map Φ M N f g hg =
      F.map g ≫ FunctorImageCompletion.comparison Φ N := by
  simp only [FunctorImageCompletion.comparison, map,
    CochainComplex.sequentialHomotopyLimitCoefficientIso_hom, Category.assoc]
  rw [← CochainComplex.sequentialHomotopyLimitCoefficientMap_naturality,
    ← Category.assoc, ← F.map_comp, HomotopyCompletion.comparison_naturality,
    F.map_comp, Category.assoc]

/-- Strict coefficient-image limits retain the same original full-product
map and the actual mapped finite-column tower morphism. -/
@[reassoc]
theorem strict_naturality :
    (FunctorImageCompletion.strictIso Φ M).hom ≫ lim.map (Functor.whiskerRight a F) =
      F.map g ≫ (FunctorImageCompletion.strictIso Φ N).hom := by
  simp only [FunctorImageCompletion.strictIso, Iso.trans_hom, Functor.mapIso_hom,
    CochainComplex.sequentialLimitCoefficientIso_hom, Category.assoc]
  rw [← limit.map_post, ← Category.assoc, ← F.map_comp,
    ColumnLimit.productLimitIso_naturality, F.map_comp, Category.assoc]

/-- Native homology of the actual mapped-column comparison preserves the
same mixed/coefficient map, with its complete source and target models. -/
@[reassoc]
theorem homology_naturality (n : ℤ) :
    homologyMap (F.map g) n ≫ (FunctorImageCompletion.homologyIso Φ N n).hom =
      (FunctorImageCompletion.homologyIso Φ M n).hom ≫ homologyMap (map Φ M N f g hg) n := by
  simpa only [FunctorImageCompletion.homologyIso, asIso_hom, ← homologyMap_comp] using
    congrArg (fun h => homologyMap h n) (comparison_naturality Φ M N f g hg).symm

/-- The actual Milnor sequence images retain the original normalized
model map and its native mapped finite-column morphism. -/
@[reassoc]
theorem milnor_naturality (n : ℤ) :
    Φ.mapShortComplex.map (CompletionMilnor.sequenceMap M N f g hg n) ≫
        (FunctorImageCompletion.milnorIso Φ N n).hom =
      (FunctorImageCompletion.milnorIso Φ M n).hom ≫
        sequentialMilnorShortComplexMap
          (FunctorImageCompletion.difference_epi Φ M)
          (FunctorImageCompletion.difference_epi Φ N)
          (Functor.whiskerRight a F) (n - 1) n (by omega) := by
  simp only [CompletionMilnor.sequenceMap, FunctorImageCompletion.milnorIso,
    Iso.trans_hom, Functor.mapIso_hom, Φ.mapShortComplex.map_comp, Category.assoc,
    HomologicalComplex.SequentialMilnorCoefficients.milnorIso_hom]
  rw [← Category.assoc, ← Φ.mapShortComplex.map_comp, Iso.inv_hom_id,
    Φ.mapShortComplex.map_id, Category.id_comp,
    HomologicalComplex.SequentialMilnorCoefficients.milnorMap_tower_naturality]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageModelNaturality
