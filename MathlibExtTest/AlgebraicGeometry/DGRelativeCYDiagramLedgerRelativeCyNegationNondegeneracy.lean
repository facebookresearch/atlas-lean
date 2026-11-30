/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerRelativeCyNegationNondegeneracy
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Tests for negation of relative Calabi–Yau maps

Evaluate the negated identity on a representable DG module whose value is the rational line
in degree zero. Then use the relative theorem to transport nondegeneracy in both directions.
-/

namespace MathlibExtTest.AlgebraicGeometry.DGRelativeCYDiagramLedgerRelativeCyNegationNondegeneracy

open CategoryTheory MonoidalCategory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

private abbrev RationalCochains := CochainComplex (ModuleCat ℚ) ℤ

-- The one-object enrichment uses the canonical monoid structure on the tensor unit.
private noncomputable local instance : EnrichedCategory RationalCochains Unit where
  Hom _ _ := 𝟙_ RationalCochains
  id _ := MonObj.one (X := 𝟙_ RationalCochains)
  comp _ _ _ := MonObj.mul (X := 𝟙_ RationalCochains)
  id_comp _ _ := by simp only [MonObj.one_mul, Iso.inv_hom_id]
  comp_id _ _ := by simp only [MonObj.mul_one, Iso.inv_hom_id]
  assoc _ _ _ _ := by rw [MonObj.mul_assoc]; simp

private noncomputable abbrev scalarCategory : DGCat ℚ := ⟨Unit⟩

private noncomputable def scalarModule : DGFunctor ℚ Unitᵒᵖ RationalCochains :=
  ⟨dgRepresentable ℚ Unit.unit⟩

private abbrev point : Unitᵒᵖ := op Unit.unit

private noncomputable def degreeZero : (scalarModule.toEnrichedFunctor.obj point).X 0 ≅
    ModuleCat.of ℚ ℚ := by
  have h : scalarModule.toEnrichedFunctor.obj point = 𝟙_ RationalCochains :=
    dgRepresentable_obj ℚ Unit.unit point
  exact eqToIso (congrArg (fun K : RationalCochains ↦ K.X 0) h) ≪≫
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat ℚ))

example : degreeZero.hom
    ((moduleComponent (negatedModuleMap (C := scalarCategory) (𝟙 scalarModule)) point).f 0
      (degreeZero.inv (1 : ℚ))) = (-1 : ℚ) := by
  rw [moduleComponent_negatedModuleMap_id (C := scalarCategory) scalarModule point]
  simp

example : QuasiIso
    (moduleComponent (negatedModuleMap (C := scalarCategory) (𝟙 scalarModule)) point) := by
  rw [moduleComponent_negatedModuleMap_id (C := scalarCategory) scalarModule point]
  let _ : IsIso (-(𝟙 (scalarModule.toEnrichedFunctor.obj point))) :=
    ⟨⟨-(𝟙 _), by simp, by simp⟩⟩
  infer_instance

universe u

example (k : Type u) [Field k] (A B : DGCat k)
    (S : NegativeTraceSystem k) (f : A ⟶ B) (DA : CYCategoryData S A) (DB : CYCategoryData S B)
    (F : RelativeCYContext S f DA DB) (n : ℤ) (a : RelativeNegativeClass S f n)
    (C : RelativeConeContext F n) (M : RelativeCYMapModel F n a C) (N : NegatedRelativeCYMaps M) :
    IsRelativeCalabiYau N.negated ↔ IsRelativeCalabiYau M :=
  relative_cy_negation_nondegeneracy k A B S f DA DB F n a C M N

end MathlibExtTest.AlgebraicGeometry.DGRelativeCYDiagramLedgerRelativeCyNegationNondegeneracy
