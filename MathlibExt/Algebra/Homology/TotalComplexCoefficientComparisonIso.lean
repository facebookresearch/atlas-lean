/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexCoefficientComparison
public import MathlibExt.Algebra.Homology.TotalComplexMap

/-!
# Identifying the canonical coefficient map with the existing total Isos

The unconditional coefficient comparison is the inverse of the existing
mapTotalIso whenever its original preservation hypotheses hold. For finite
total fibers it is the inverse of mapTotalIsoOfHasTotal, using only additivity
and the two specified totals. Both identifications preserve the original
summand inclusions and use the same total complexes and coefficient maps.
The original total-comparison hypotheses remain explicit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w₁ w₂ w

namespace HomologicalComplex₂.CoefficientTotal

variable {C : Type u} [Category.{v} C] [Preadditive C]
    {D : Type u'} [Category.{v'} D] [Preadditive D]
    (Φ : C ⥤ D) [Φ.Additive]
    {I₁ : Type w₁} {I₂ : Type w₂} {J : Type w}
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
    [TotalComplexShape c₁ c₂ c] [DecidableEq J]
    (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c]
    [(((Φ.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K).HasTotal c]

section PreservedFibers

variable [∀ j, HasColimitsOfShape (Discrete (TotalFiber c₁ c₂ c j)) C]
    [∀ j, HasColimitsOfShape (Discrete (TotalFiber c₁ c₂ c j)) D]
    [∀ j, PreservesColimitsOfShape (Discrete (TotalFiber c₁ c₂ c j)) Φ]

/-- The canonical map is the existing preservation comparison in its inverse direction. -/
theorem comparison_eq_mapTotalIso_inv :
    comparison Φ c K = (HomologicalComplex₂.mapTotalIso Φ c K).inv := by
  ext j i₁ i₂ h
  change (mapBicomplex Φ K).ιTotal c i₁ i₂ j h ≫ comparisonX Φ c K j =
    (mapBicomplex Φ K).ιTotal c i₁ i₂ j h ≫ (mapTotalXIso Φ c K j).inv
  rw [ι_comparisonX, mapped_ιTotal_comp_mapTotalXIso_inv]

/-- Its invertibility follows from the existing Iso, without assuming the output property. -/
theorem comparison_isIso_of_preservedFibers : IsIso (comparison Φ c K) := by
  rw [comparison_eq_mapTotalIso_inv]
  infer_instance

@[reassoc]
theorem comparison_comp_mapTotalIso_hom :
    comparison Φ c K ≫ (HomologicalComplex₂.mapTotalIso Φ c K).hom = 𝟙 _ := by
  rw [comparison_eq_mapTotalIso_inv, Iso.inv_hom_id]

end PreservedFibers

section FiniteFibers

variable [FiniteTotalFibers c₁ c₂ c]

/-- Finite total fibers identify the same map with the existing per-bicomplex Iso. -/
theorem comparison_eq_mapTotalIsoOfHasTotal_inv :
    comparison Φ c K = (HomologicalComplex₂.mapTotalIsoOfHasTotal Φ c K).inv := by
  ext j i₁ i₂ h
  change (mapBicomplex Φ K).ιTotal c i₁ i₂ j h ≫ comparisonX Φ c K j =
    (mapBicomplex Φ K).ιTotal c i₁ i₂ j h ≫ (mapTotalXIsoOfHasTotal Φ c K j).inv
  rw [ι_comparisonX, mapped_ιTotal_comp_mapTotalXIsoOfHasTotal_inv]

/-- Additivity and finite fibers give the specified total-comparison isomorphism. -/
theorem comparison_isIso_of_finiteFibers : IsIso (comparison Φ c K) := by
  rw [comparison_eq_mapTotalIsoOfHasTotal_inv]
  infer_instance

@[reassoc]
theorem comparison_comp_mapTotalIsoOfHasTotal_hom :
    comparison Φ c K ≫ (HomologicalComplex₂.mapTotalIsoOfHasTotal Φ c K).hom = 𝟙 _ := by
  rw [comparison_eq_mapTotalIsoOfHasTotal_inv, Iso.inv_hom_id]

end FiniteFibers

end HomologicalComplex₂.CoefficientTotal
