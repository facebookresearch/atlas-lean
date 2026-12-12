/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Cycles
public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.OrdinaryPushout
public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Homology
public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.SourceCycles
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic

/-!
# A nonzero degree-minus-one Mayer–Vietoris class over ZMod 4

Both span legs multiply by 2 on a module concentrated in degree zero.
The signed span map sends x to (2x,-2x). Its kernel contains the nonzero
element 2. The native cone therefore has a genuine degree-minus-one
homology class represented by 2 in the shifted-source summand. The actual
connecting morphism sends this class to -2 = 2 in the source homology,
so neither the class nor its connecting image is zero.
The ordinary pushout comparison kills this class and consequently fails
to be a quasi-isomorphism for this nonmonomorphic span.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex
open scoped TensorProduct

namespace HomotopyPushoutZModFour

abbrev R := ZMod 4
abbrev A : ModuleCat R := ModuleCat.of R R
abbrev c := ComplexShape.up ℤ

def twice : A ⟶ A := ModuleCat.ofHom ((2 : R) • LinearMap.id)

abbrev singleFunctor := HomologicalComplex.single (ModuleCat R) c (0 : ℤ)
abbrev X : CochainComplex (ModuleCat R) ℤ := singleFunctor.obj A
abbrev leg : X ⟶ X := singleFunctor.map twice
abbrev P := CochainComplex.HomotopyPushout.obj leg leg

theorem twice_square : twice ≫ twice = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change (2 : R) • ((2 : R) • x) = 0
  rw [smul_smul, show (2 : R) * 2 = 0 by decide, zero_smul]

theorem leg_square : leg ≫ leg = 0 := by
  simpa only [leg, ← Functor.map_comp, twice_square, Functor.map_zero]

theorem leg_signedSpanMap :
    leg ≫ CochainComplex.HomotopyPushout.signedSpanMap leg leg = 0 := by
  apply biprod.hom_ext
  · simp [Category.assoc, leg_square]
  · simp [Category.assoc, leg_square]

/-- The representative 2 in the actual cone's shifted-source summand. -/
def representative : X.X 0 ⟶ P.X (-1) :=
  leg.f 0 ≫
    (CochainComplex.mappingCone.inl
      (CochainComplex.HomotopyPushout.signedSpanMap leg leg)).v 0 (-1) (by decide)

/-- The representative is closed because its image under the signed span is 4. -/
theorem representative_closed : representative ≫ P.d (-1) 0 = 0 := by
  unfold representative
  rw [Category.assoc,
    CochainComplex.mappingCone.inl_v_d _ 0 (-1) 1 (by decide) (by decide)]
  simp only [Preadditive.comp_sub, Category.assoc]
  have h := HomologicalComplex.congr_hom leg_signedSpanMap 0
  simpa [HomologicalComplex.single_obj_d, Category.assoc] using
    congrArg (fun z => z ≫
      (CochainComplex.mappingCone.inr
        (CochainComplex.HomotopyPushout.signedSpanMap leg leg)).f 0) h

/-- A cycle map into the actual native cone cycle object. -/
def cycle : X.X 0 ⟶ P.cycles (-1) :=
  P.liftCycles representative 0 (by simp) representative_closed

/-- The corresponding homology-class map. -/
def classMap : X.X 0 ⟶ P.homology (-1) := cycle ≫ P.homologyπ (-1)

abbrev sourceHomologyIso : X.homology 0 ≅ A :=
  HomologicalComplex.singleObjHomologySelfIso c (0 : ℤ) A

/-- The native Mayer–Vietoris boundary sends the represented class to minus
the source representative. -/
theorem classMap_boundary :
    classMap ≫ CochainComplex.HomotopyPushout.boundary leg leg (-1) ≫
      sourceHomologyIso.hom =
      -(leg.f 0 ≫ (HomologicalComplex.singleObjXSelf c (0 : ℤ) A).hom) := by
  unfold classMap
  rw [Category.assoc, CochainComplex.HomotopyPushout.cycles_boundary_assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
  rw [HomologicalComplex.singleObjCyclesSelfIso_hom,
    CochainComplex.HomotopyPushout.cycles_boundary_middle_assoc]
  simp [cycle, representative, Category.assoc, HomologicalComplex.liftCycles_i,
    CochainComplex.mappingCone.inl_v_fst_v, Preadditive.comp_neg]

/-- The residue class 1 gives the class represented by 2. -/
def classTwo : P.homology (-1) :=
  classMap ((HomologicalComplex.singleObjXSelf c (0 : ℤ) A).inv (1 : R))

/-- The actual degree-minus-one connecting image is the nonzero residue 2. -/
theorem boundary_classTwo :
    sourceHomologyIso.hom
      (CochainComplex.HomotopyPushout.boundary leg leg (-1) classTwo) = (2 : R) := by
  have he : leg.f 0 ≫ (HomologicalComplex.singleObjXSelf c (0 : ℤ) A).hom =
      (HomologicalComplex.singleObjXSelf c (0 : ℤ) A).hom ≫ twice := by
    simp [leg, HomologicalComplex.single_map_f_self, Category.assoc]
  have h := classMap_boundary
  rw [he] at h
  have hm := congrArg
    (fun z : X.X 0 ⟶ A => (HomologicalComplex.singleObjXSelf c (0 : ℤ) A).inv ≫ z) h
  simp only [Category.assoc, Preadditive.comp_neg, Iso.inv_hom_id_assoc] at hm
  have hv := congrArg (fun z : A ⟶ A => z (1 : R)) hm
  have hb : sourceHomologyIso.hom
      (CochainComplex.HomotopyPushout.boundary leg leg (-1) classTwo) = -(2 : R) := by
    simpa [classTwo, twice] using hv
  exact hb.trans (by decide)

example : (2 : R) ≠ 0 := by decide

theorem classTwo_ne_zero : classTwo ≠ 0 := by
  intro h
  have hb := boundary_classTwo
  rw [h] at hb
  have hz : (2 : R) = 0 := hb.symm.trans (by simp)
  exact (by decide : (2 : R) ≠ 0) hz

example : CochainComplex.HomotopyPushout.boundary leg leg (-1) classTwo ≠ 0 := by
  intro h
  have hb := boundary_classTwo
  rw [h] at hb
  have hz : (2 : R) = 0 := hb.symm.trans (by simp)
  exact (by decide : (2 : R) ≠ 0) hz

example : (CochainComplex.HomotopyPushout.homologySequence leg leg (-1)).Exact :=
  CochainComplex.HomotopyPushout.homologySequence_exact leg leg (-1)

/-- The ordinary pushout loses the genuine source-kernel class. -/
theorem classMap_comparison :
    classMap ≫ HomologicalComplex.homologyMap
      (CochainComplex.HomotopyPushout.comparison leg leg) (-1) = 0 := by
  have ha : leg.f 0 ≫
      (CochainComplex.HomotopyPushout.signedSpanMap leg leg).f 0 = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      HomologicalComplex.congr_hom leg_signedSpanMap 0
  have hd : leg.f 0 ≫ X.d 0 1 = 0 := by
    simp [HomologicalComplex.single_obj_d]
  simpa only [classMap, cycle, representative,
    CochainComplex.HomotopyPushout.sourceCycle] using
    CochainComplex.HomotopyPushout.sourceCycle_comparison leg leg (-1) (leg.f 0) ha hd

theorem comparison_classTwo :
    HomologicalComplex.homologyMap
      (CochainComplex.HomotopyPushout.comparison leg leg) (-1) classTwo = 0 := by
  have h := congrArg
    (fun z : X.X 0 ⟶ (pushout leg leg).homology (-1) =>
      z ((HomologicalComplex.singleObjXSelf c (0 : ℤ) A).inv (1 : R)))
    classMap_comparison
  simpa [classTwo] using h

example : ¬ QuasiIso (CochainComplex.HomotopyPushout.comparison leg leg) := by
  intro hq
  have hi : IsIso (HomologicalComplex.homologyMap
      (CochainComplex.HomotopyPushout.comparison leg leg) (-1)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (hq.quasiIsoAt (-1))
  letI := hi
  have hm : classMap = 0 :=
    (cancel_mono (HomologicalComplex.homologyMap
      (CochainComplex.HomotopyPushout.comparison leg leg) (-1))).1 (by
        simpa only [zero_comp] using classMap_comparison)
  exact classTwo_ne_zero (by simp [classTwo, hm])

end HomotopyPushoutZModFour

