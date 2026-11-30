/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerRelativeCyNegationNondegeneracy
import Mathlib.Algebra.Homology.Single

/-!
# Tests for negation of relative Calabi–Yau maps

Check the sign and quasi-isomorphism on the rational line concentrated in degree zero,
then use the relative theorem to transport nondegeneracy in both directions.
-/

namespace MathlibExtTest.AlgebraicGeometry.DGRelativeCYDiagramLedgerRelativeCyNegationNondegeneracy

open CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

private abbrev rationalLine : ModuleCat ℚ := ModuleCat.of ℚ ℚ

private noncomputable def oneTerm : CochainComplex (ModuleCat ℚ) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj rationalLine

private noncomputable def degreeZero : oneTerm.X 0 ≅ rationalLine :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 rationalLine

example : degreeZero.hom ((-(𝟙 oneTerm)).f 0 (degreeZero.inv (1 : ℚ))) = (-1 : ℚ) := by
  simp

example : QuasiIso (-(𝟙 oneTerm)) := by
  let _ : IsIso (-(𝟙 oneTerm)) := ⟨⟨-(𝟙 oneTerm), by simp, by simp⟩⟩
  infer_instance

universe u

example (k : Type u) [Field k] (A B : DGCat k)
    (S : NegativeTraceSystem k) (f : A ⟶ B) (DA : CYCategoryData S A) (DB : CYCategoryData S B)
    (F : RelativeCYContext S f DA DB) (n : ℤ) (a : RelativeNegativeClass S f n)
    (C : RelativeConeContext F n) (M : RelativeCYMapModel F n a C) (N : NegatedRelativeCYMaps M) :
    IsRelativeCalabiYau N.negated ↔ IsRelativeCalabiYau M :=
  relative_cy_negation_nondegeneracy k A B S f DA DB F n a C M N

end MathlibExtTest.AlgebraicGeometry.DGRelativeCYDiagramLedgerRelativeCyNegationNondegeneracy
