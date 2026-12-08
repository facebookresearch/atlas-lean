/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialTailDerivedAgreement
public import MathlibExt.Algebra.Homology.SequentialHolimMilnorCoefficients
public import MathlibExt.CategoryTheory.Limits.Shapes.ProductFunctorComparison

/-!
# Actual coefficient and Milnor maps commute with native tail restriction

The original native product comparison commutes with the actual tail
selection by its existing reindexed-product formula. Native first and
second fiber coordinates therefore prove the original tail/coefficient
square for the actual shifted-cone holim maps, using additivity alone.

Exact coefficients and the original homology comparison give the same
square for the actual Milnor middle map. With the full native Rlim and
exact coefficient hypotheses, the original realizations give the Rlim
tail/coefficient square. No completion construction or general coefficient-
transformation engine is duplicated.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialTailCoefficientSquare

universe uC vC uD vD

variable (k : ℕ) {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
  (Φ : C ⥤ D) [Φ.Additive] (K : ℕᵒᵖ ⥤ CochainComplex C ℤ)

@[reassoc]
theorem product_square :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (SequentialTailDifference.selection k K) ≫
        piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun n => (SequentialTailDifference.tail k K).obj (op n)) =
      piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n => K.obj (op n)) ≫
        SequentialTailDifference.selection k (K ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) := by
  simpa only [SequentialTailDifference.selection_eq_map', Functor.map_id] using
    Pi.map'_piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
      (fun n : ℕ => n + k) (fun _ => 𝟙 _)

/-- The two original native fiber coordinates fix the entire actual
coefficient/tail comparison square. -/
@[reassoc]
theorem square :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (SequentialTailNativeHolim.map k K) ≫
        sequentialHomotopyLimitCoefficientMap Φ (SequentialTailDifference.tail k K) =
      sequentialHomotopyLimitCoefficientMap Φ K ≫
        SequentialTailNativeHolim.map k (K ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) := by
  ext q
  apply NativeKernelFiber.ext_to (sequentialDifference
    (SequentialTailDifference.tail k (K ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)))) q
  · have hp := congrArg (fun f => f.f q) (product_square k Φ K)
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at hp
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc,
      NativeSequentialHolimCoordinates.coefficient_first, SequentialTailNativeHolim.map_first]
    rw [← Φ.map_comp_assoc, SequentialTailNativeHolim.map_first, Φ.map_comp]
    simp only [Category.assoc]
    rw [hp]
  · have hp := congrArg (fun f => f.f (q - 1)) (product_square k Φ K)
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at hp
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc,
      NativeSequentialHolimCoordinates.coefficient_second, SequentialTailNativeHolim.map_second]
    rw [← Φ.map_comp_assoc, SequentialTailNativeHolim.map_second, Φ.map_comp]
    simp only [Category.assoc]
    rw [hp]

section Exact

variable [EnoughInjectives C] [CountableAB4Star C] [EnoughInjectives D] [CountableAB4Star D]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

/-- This is the original published Milnor middle coefficient map and
the original native tail homology map, not a selected completion map. -/
@[reassoc]
theorem milnor_middle_square (q : ℤ) :
    Φ.map (homologyMap (SequentialTailNativeHolim.map k K) q) ≫
        SequentialHolimMilnorCoefficients.middle Φ (SequentialTailDifference.tail k K) q =
      SequentialHolimMilnorCoefficients.middle Φ K q ≫
        homologyMap (SequentialTailNativeHolim.map k
          (K ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ))) q := by
  dsimp only [SequentialHolimMilnorCoefficients.middle]
  rw [← Category.assoc, NativeCoefficientHomology.iso_hom_naturality]
  simp only [Category.assoc]
  rw [← homologyMap_comp, square, homologyMap_comp]

end Exact

section Derived

variable [EnoughInjectives C] [CountableAB4Star C] [EnoughInjectives D] [CountableAB4Star D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)] [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [∀ (J : Type) [Countable J], PreservesLimitsOfShape (Discrete J) Φ]

/-- The original Rlim realizations transfer the actual holim square
to the same native tail and exact-coefficient maps on Rlim. -/
@[reassoc]
theorem Rlim_square (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    Φ.mapDerivedCategory.map
        (SequentialCofinalDerivedLimit.reindexedMap (SequentialCofinalIndex.tail k) I) ≫
        AbelianInverseSystemCoefficients.derivedMap Φ
          ((SequentialCofinalReindexing.complexes (SequentialCofinalIndex.tail k)).obj I) =
      AbelianInverseSystemCoefficients.derivedMap Φ I ≫
        SequentialCofinalDerivedLimit.reindexedMap (SequentialCofinalIndex.tail k)
          ((AbelianInverseSystemCoefficients.complexes Φ).obj I) := by
  apply (cancel_mono (AbelianInverseSystemDerivedLimit.realization
    ((AbelianInverseSystemCoefficients.complexes Φ).obj
      ((SequentialCofinalReindexing.complexes (SequentialCofinalIndex.tail k)).obj I))).hom).1
  simp only [AbelianInverseSystemCoefficients.derivedMap, Category.assoc]
  rw [← SequentialTailDerivedAgreement.agreement]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Φ.mapDerivedCategory.map_comp_assoc, ← SequentialTailDerivedAgreement.agreement,
    Φ.mapDerivedCategory.map_comp]
  simp only [Category.assoc]
  rw [Φ.mapDerivedCategoryFactors_hom_naturality_assoc,
    ← Functor.map_comp, square, Functor.map_comp]
  simp only [Category.assoc]

end Derived

end CochainComplex.SequentialTailCoefficientSquare
