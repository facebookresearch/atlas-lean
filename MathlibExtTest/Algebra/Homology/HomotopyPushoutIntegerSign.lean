/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Homology
public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Symmetry
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# The integer sign of the Mayer–Vietoris boundary

For the zero span on the degree-zero complex of integers, the source
element 1 is a cycle in the native cone in degree minus one. The actual
connecting morphism sends its homology class to -1. Unlike the residue
2 in ZMod 4, this example distinguishes the negative sign from a positive
source projection and from a zero connecting morphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomotopyPushoutIntegerSign

abbrev A : ModuleCat ℤ := ModuleCat.of ℤ ℤ
abbrev c := ComplexShape.up ℤ
abbrev X : CochainComplex (ModuleCat ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat ℤ) c (0 : ℤ)).obj A
abbrev zeroLeg : X ⟶ X := 0
abbrev P := CochainComplex.HomotopyPushout.obj zeroLeg zeroLeg

/-- The actual source summand of the degree-minus-one cone term. -/
def representative : X.X 0 ⟶ P.X (-1) :=
  (CochainComplex.mappingCone.inl
    (CochainComplex.HomotopyPushout.signedSpanMap zeroLeg zeroLeg)).v 0 (-1) (by decide)

theorem representative_closed : representative ≫ P.d (-1) 0 = 0 := by
  unfold representative
  rw [CochainComplex.mappingCone.inl_v_d _ 0 (-1) 1 (by decide) (by decide)]
  simp [CochainComplex.HomotopyPushout.signedSpanMap,
    HomologicalComplex.single_obj_d]

def cycle : X.X 0 ⟶ P.cycles (-1) :=
  P.liftCycles representative 0 (by simp) representative_closed

def classMap : X.X 0 ⟶ P.homology (-1) := cycle ≫ P.homologyπ (-1)

abbrev sourceHomologyIso : X.homology 0 ≅ A :=
  HomologicalComplex.singleObjHomologySelfIso c (0 : ℤ) A

/-- The boundary is minus the source coordinate on genuine homology classes. -/
theorem classMap_boundary :
    classMap ≫ CochainComplex.HomotopyPushout.boundary zeroLeg zeroLeg (-1) ≫
      sourceHomologyIso.hom = -(HomologicalComplex.singleObjXSelf c (0 : ℤ) A).hom := by
  unfold classMap
  rw [Category.assoc, CochainComplex.HomotopyPushout.cycles_boundary_assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
  rw [HomologicalComplex.singleObjCyclesSelfIso_hom,
    CochainComplex.HomotopyPushout.cycles_boundary_middle_assoc]
  simp [cycle, representative, Category.assoc, HomologicalComplex.liftCycles_i,
    CochainComplex.mappingCone.inl_v_fst_v, Preadditive.comp_neg]

def classOne : P.homology (-1) :=
  classMap ((HomologicalComplex.singleObjXSelf c (0 : ℤ) A).inv (1 : ℤ))

/-- The class represented by 1 has connecting image -1 in integer homology. -/
theorem boundary_classOne :
    sourceHomologyIso.hom
      (CochainComplex.HomotopyPushout.boundary zeroLeg zeroLeg (-1) classOne) = (-1 : ℤ) := by
  have hm := congrArg
    (fun z : X.X 0 ⟶ A => (HomologicalComplex.singleObjXSelf c (0 : ℤ) A).inv ≫ z)
    classMap_boundary
  simp only [Category.assoc, Preadditive.comp_neg, Iso.inv_hom_id, Preadditive.neg_comp,
    Category.comp_id]
    at hm
  have hv := congrArg (fun z : A ⟶ A => z (1 : ℤ)) hm
  simpa [classOne] using hv

example : classOne ≠ 0 := by
  intro h
  have hb := boundary_classOne
  rw [h] at hb
  have hz : (-1 : ℤ) = 0 := hb.symm.trans (by simp)
  exact (by decide : (-1 : ℤ) ≠ 0) hz

example : sourceHomologyIso.hom
    (CochainComplex.HomotopyPushout.boundary zeroLeg zeroLeg (-1) classOne) ≠ (1 : ℤ) := by
  rw [boundary_classOne]
  decide

example : (CochainComplex.HomotopyPushout.homologySequence zeroLeg zeroLeg (-1)).Exact :=
  CochainComplex.HomotopyPushout.homologySequence_exact zeroLeg zeroLeg (-1)

example : representative ≫
    (CochainComplex.HomotopyPushout.swapIso zeroLeg zeroLeg).hom.f (-1) =
      -representative :=
  CochainComplex.HomotopyPushout.inl_swapIso_hom_f zeroLeg zeroLeg (-1)

end HomotopyPushoutIntegerSign
