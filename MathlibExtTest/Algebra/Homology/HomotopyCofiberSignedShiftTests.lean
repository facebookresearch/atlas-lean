/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.Algebra.Homology.HomotopyCofiberSignedShift
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.Grp.Abelian
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero signed cone coordinates and a noninvertible coefficient map

The cone of twice the singleton identity has a source coordinate in degree
minus one and a target coordinate in degree zero. After shifting by one,
the native comparison negates the source coordinate in degree minus two
and retains the target coordinate in degree minus one. Integer units and
rational half-units detect these different signs. Degree zero is then
off the support of the shifted cone.

Multiplication by two on the forgetful functor from integer modules to
abelian groups is not surjective at the integer module. Its actual arrow
map nevertheless satisfies both the strict cone-shift square and the
coefficient square through the native coefficient shift comparisons.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.mappingCone

namespace HomotopyCofiberSignedShiftTests

noncomputable section

section ScalarModel

variable (R : Type) [Ring R]

private abbrev C := ModuleCat.{0} R
private abbrev V : C R := ModuleCat.of R R
private abbrev K : CochainComplex (C R) ℤ :=
  (HomologicalComplex.single (C R) (ComplexShape.up ℤ) 0).obj (V R)
private abbrev φ : K R ⟶ K R := (2 : ℤ) • 𝟙 (K R)
private def zeroIso : (K R).X 0 ≅ V R :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (V R)
private abbrev θ := shiftIso (φ R) (1 : ℤ)

private def sourceUnit :
    V R ⟶ ((mappingCone (φ R))⟦(1 : ℤ)⟧).X (-2) :=
  (zeroIso R).inv ≫
    HomologicalComplex.homotopyCofiber.inlX (φ R) 0 (-1) (by norm_num)

private def sourceReader :
    (mappingCone ((φ R)⟦(1 : ℤ)⟧')).X (-2) ⟶ V R :=
  HomologicalComplex.homotopyCofiber.fstX ((φ R)⟦(1 : ℤ)⟧')
    (-2) (-1) (by norm_num) ≫ (zeroIso R).hom

private def targetUnit :
    V R ⟶ ((mappingCone (φ R))⟦(1 : ℤ)⟧).X (-1) :=
  (zeroIso R).inv ≫ HomologicalComplex.homotopyCofiber.inrX (φ R) 0

private def targetReader :
    (mappingCone ((φ R)⟦(1 : ℤ)⟧')).X (-1) ⟶ V R :=
  HomologicalComplex.homotopyCofiber.sndX ((φ R)⟦(1 : ℤ)⟧') (-1) ≫
    (zeroIso R).hom

private lemma sourceUnit_comparison_reader :
    sourceUnit R ≫ (θ R).hom.f (-2) ≫ sourceReader R =
      (1 : ℤ).negOnePow • 𝟙 (V R) := by
  have h := inlX_shiftIso_hom_f (φ R) 1 (-2) (-1) (by norm_num)
  have h' := congrArg (fun z => (zeroIso R).inv ≫ z ≫
    HomologicalComplex.homotopyCofiber.fstX ((φ R)⟦(1 : ℤ)⟧')
      (-2) (-1) (by norm_num) ≫ (zeroIso R).hom) h
  simpa only [sourceUnit, sourceReader, θ, Category.assoc,
    Linear.comp_units_smul, Linear.units_smul_comp,
    HomologicalComplex.homotopyCofiber.inlX_fstX_assoc,
    Iso.inv_hom_id, Category.comp_id] using h'

private lemma targetUnit_comparison_reader :
    targetUnit R ≫ (θ R).hom.f (-1) ≫ targetReader R = 𝟙 (V R) := by
  have h := inrX_shiftIso_hom_f (φ R) 1 (-1)
  have h' := congrArg (fun z => (zeroIso R).inv ≫ z ≫
    HomologicalComplex.homotopyCofiber.sndX ((φ R)⟦(1 : ℤ)⟧') (-1) ≫
      (zeroIso R).hom) h
  simpa only [targetUnit, targetReader, θ, Category.assoc,
    HomologicalComplex.homotopyCofiber.inrX_sndX_assoc,
    Iso.inv_hom_id, Category.comp_id] using h'

private lemma shifted_off_support_zero :
    IsZero (((mappingCone (φ R))⟦(1 : ℤ)⟧).X 0) := by
  change IsZero ((mappingCone (φ R)).X 1)
  apply (CochainComplex.mappingCone.isZero_X_iff (φ R) 1).2
  exact ⟨HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (V R) 2 (by decide),
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (V R) 1 (by decide)⟩

end ScalarModel

example :
    (sourceUnit ℤ ≫ (θ ℤ).hom.f (-2) ≫ sourceReader ℤ).hom (1 : ℤ) = -1 ∧
    (targetUnit ℤ ≫ (θ ℤ).hom.f (-1) ≫ targetReader ℤ).hom (1 : ℤ) = 1 ∧
    (sourceUnit ℚ ≫ (θ ℚ).hom.f (-2) ≫ sourceReader ℚ).hom (1 / 2 : ℚ) = -(1 / 2 : ℚ) ∧
    (targetUnit ℚ ≫ (θ ℚ).hom.f (-1) ≫ targetReader ℚ).hom (1 / 2 : ℚ) = (1 / 2 : ℚ) ∧
    sourceUnit ℤ ≠ 0 ∧ sourceUnit ℚ ≠ 0 ∧
    IsZero (((mappingCone (φ ℚ))⟦(1 : ℤ)⟧).X 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, shifted_off_support_zero ℚ⟩
  · rw [sourceUnit_comparison_reader]
    change (-1 : ℤ) • (1 : ℤ) = -1
    simp only [neg_one_zsmul]
  · rw [targetUnit_comparison_reader]
    rfl
  · rw [sourceUnit_comparison_reader]
    change (-1 : ℤ) • (1 / 2 : ℚ) = -(1 / 2 : ℚ)
    simp only [neg_one_zsmul]
  · rw [targetUnit_comparison_reader]
    rfl
  · intro hz
    have h := sourceUnit_comparison_reader ℤ
    rw [hz, zero_comp] at h
    have h1 := ConcreteCategory.congr_hom h (1 : ℤ)
    change (0 : ℤ) = (-1 : ℤ) • (1 : ℤ) at h1
    simp only [neg_one_zsmul] at h1
    norm_num at h1
  · intro hz
    have h := sourceUnit_comparison_reader ℚ
    rw [hz, zero_comp] at h
    have h1 := ConcreteCategory.congr_hom h (1 : ℚ)
    change (0 : ℚ) = (-1 : ℤ) • (1 : ℚ) at h1
    simp only [neg_one_zsmul] at h1
    norm_num at h1

private abbrev D := AddCommGrpCat.{0}
private abbrev F : C ℤ ⥤ D := forget₂ (C ℤ) D
private abbrev η : F ⟶ F := (ModuleCat.smulNatTrans ℤ (2 : ℤ)).asHom
private abbrev φF := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (φ ℤ)
private abbrev H := homotopyCofiberFunctor (C := D)
  (c := ComplexShape.up ℤ) (fun j => ⟨j - 1, by simp⟩)
private abbrev shiftD := CategoryTheory.shiftFunctor (CochainComplex D ℤ) (1 : ℤ)
private abbrev aη := ((Functor.mapArrowFunctor _ _).map
  (η.mapHomologicalComplex (ComplexShape.up ℤ))).app (Arrow.mk (φ ℤ))
private abbrev aηn := ((Functor.mapArrowFunctor _ _).map
  (η.mapHomologicalComplex (ComplexShape.up ℤ))).app (Arrow.mk ((φ ℤ)⟦(1 : ℤ)⟧'))
private abbrev δ := coefficientShiftArrowIso (φ ℤ) F (1 : ℤ)

example :
    (η.app (V ℤ)).hom (1 : ℤ) = 2 ∧
    ¬ Function.Surjective (η.app (V ℤ)).hom ∧
    (shiftD.map (H.map aη) ≫ (shiftIso φF 1).hom =
      (shiftIso φF 1).hom ≫ H.map (shiftD.mapArrow.map aη)) ∧
    (shiftD.map (H.map aη) ≫ (shiftIso φF 1).hom ≫ H.map δ.inv =
      (shiftIso φF 1).hom ≫ H.map δ.inv ≫ H.map aηn) := by
  refine ⟨?_, ?_, shiftIso_naturality φF aη 1,
    shiftIso_coefficient_naturality (φ ℤ) F F η 1⟩
  · change (2 : ℤ) • (1 : ℤ) = 2
    norm_num
  · intro hs
    obtain ⟨x, hx⟩ := hs (1 : ℤ)
    change (2 : ℤ) • x = 1 at hx
    norm_num [smul_eq_mul] at hx
    omega

#print axioms CochainComplex.mappingCone.inlX_shiftIso_hom_f
#print axioms CochainComplex.mappingCone.inrX_shiftIso_hom_f
#print axioms CochainComplex.mappingCone.shiftIso_naturality
#print axioms CochainComplex.mappingCone.shiftIso_coefficient_naturality

end

end HomotopyCofiberSignedShiftTests
