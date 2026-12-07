/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExtTest.Algebra.Homology.DerivedCoextensionDyadicData
public import MathlibExt.Algebra.Homology.SequentialConstantAdjunction
public import MathlibExt.Algebra.Homology.SequentialDerivedAdjointModels
public import MathlibExt.Algebra.Homology.SingleCoefficient
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.Linear
public meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero native derived-limit coextension value and its scalar map

Use the actual nonexact integer-to-𝔽₂ coextension and injective ℚ/ℤ module.
The original constant system is injective by the actual zero-evaluation
adjunction, and its degree-zero complex is K-injective. Both original native
composed units therefore compute that exact complex.

The native derived inverse-limit coefficient comparison carries the nonzero
coextension element to the same literal half-period under the earned
cohomology readout. Its original multiplication-by-two system map has zero
coextension, and the native units and comparison consequently give zero
derived maps. The nonzero class distinguishes those maps from the identity.
No chosen result isomorphism or assumed exactness of coextension is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite CochainComplex

namespace DerivedCoextensionConstantValue

abbrev C := DerivedCoextensionDyadicData.C
abbrev D := DerivedCoextensionDyadicData.D
abbrev M := DerivedCoextensionDyadicData.M
abbrev F := DerivedCoextensionDyadicData.F
abbrev L := DerivedCoextensionDyadicData.L
abbrev adj := DerivedCoextensionDyadicData.adj
abbrev Sys := ℕᵒᵖ ⥤ C
abbrev A := (SequentialConstantAdjunction.constant (C := C)).obj M
abbrev I := (single Sys (ComplexShape.up ℤ) 0).obj A

local instance : HasDerivedCategory C := HasDerivedCategory.standard
local instance : HasDerivedCategory D := HasDerivedCategory.standard
local instance : HasDerivedCategory Sys := HasDerivedCategory.standard
local instance : HasDerivedCategory (ℕᵒᵖ ⥤ D) := HasDerivedCategory.standard
local instance : EnoughInjectives Sys := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star Sys where
  ofShape J := by infer_instance

local instance A_injective : Injective A := SequentialConstantAdjunction.constant_injective M

local instance I_degree_injective (q : ℤ) : Injective (I.X q) := by
  by_cases hq : q = 0
  · subst q
    exact Injective.of_iso (singleObjXSelf (ComplexShape.up ℤ) 0 A).symm inferInstance
  · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 A q hq).injective

local instance I_isStrictlyGE : I.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact isZero_single_obj_X (ComplexShape.up ℤ) 0 A i (by omega)

local instance I_isKInjective : I.IsKInjective := CochainComplex.isKInjective_of_injective I 0

abbrev H : DerivedCategory D ⥤ D := SequentialDerivedAdjointModels.homologyFunctor (D := D) 0
abbrev leftDerived := SequentialDerivedAdjointComparison.RlimC (C := C) ⋙
  SequentialDerivedAdjointComparison.RF (F := F)
abbrev rightDerived := SequentialDerivedAdjointComparison.RsysF (F := F) ⋙
  SequentialDerivedAdjointComparison.RlimD (D := D)
abbrev ordinaryLeft := SequentialDerivedAdjointComparison.limC (C := C) ⋙ F

/-- Native single-coefficient homology and the actual constant limit
projection earn the literal original coextension target chart. -/
def sourceHomologyIso : (SequentialDerivedAdjointModels.leftComplex (F := F) I).homology 0 ≅ F.obj M :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).mapIso
      (SingleCoefficient.iso (ComplexShape.up ℤ) 0 ordinaryLeft A) ≪≫
    singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ordinaryLeft.obj A) ≪≫
    F.mapIso (SequentialConstantAdjunction.limitIso M)

def leftValueIso : H.obj (leftDerived.obj (DerivedCategory.Q.obj I)) ≅ F.obj M :=
  SequentialDerivedAdjointModels.leftHomologyIso (F := F) I 0 ≪≫ sourceHomologyIso

def rightValueIso : H.obj (rightDerived.obj (DerivedCategory.Q.obj I)) ≅ F.obj M :=
  SequentialDerivedAdjointModels.rightHomologyIso adj I 0 ≪≫
    ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).mapIso
      ((SequentialDerivedAdjointComparison.cochainCoefficientIso adj).app I)).symm ≪≫
    sourceHomologyIso

def leftClass : H.obj (leftDerived.obj (DerivedCategory.Q.obj I)) :=
  leftValueIso.inv.hom DerivedCoextensionDyadicData.coefficient

theorem leftClass_read : leftValueIso.hom.hom leftClass = DerivedCoextensionDyadicData.coefficient :=
  ModuleCat.hom_inv_apply _ _

theorem leftClass_ne_zero : leftClass ≠ 0 := by
  intro h
  exact DerivedCoextensionDyadicData.coefficient_ne_zero (by rw [← leftClass_read, h, map_zero])

abbrev comparisonMap := (SequentialDerivedAdjointComparison.comparison adj).hom.app
  (DerivedCategory.Q.obj I)

def rightClass : H.obj (rightDerived.obj (DerivedCategory.Q.obj I)) := (H.map comparisonMap).hom leftClass

/-- This readout uses the actual native homology comparison formula and
the original unit factor, so it fixes the value of the actual derived map. -/
theorem rightClass_read : rightValueIso.hom.hom rightClass = DerivedCoextensionDyadicData.coefficient := by
  change (H.map comparisonMap ≫ rightValueIso.hom).hom leftClass = _
  dsimp only [rightValueIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  rw [← Category.assoc, SequentialDerivedAdjointModels.homology_model_value]
  simp only [Category.assoc, ← homologyMap_comp, Iso.hom_inv_id_app,
    homologyMap_id, Category.id_comp]
  exact leftClass_read

theorem rightClass_ne_zero : rightClass ≠ 0 := by
  intro h
  exact DerivedCoextensionDyadicData.coefficient_ne_zero (by rw [← rightClass_read, h, map_zero])

/-- The original dyadic coefficient is read at its actual coextension
input one, distinguishing the comparison from the zero map. -/
theorem rightClass_read_one : (rightValueIso.hom.hom rightClass) (1 : DerivedCoextensionDyadicData.k) =
    DerivedCoextensionDyadicData.half := by
  rw [rightClass_read, DerivedCoextensionDyadicData.coefficient_read_one]

def twice : I ⟶ I := (2 : ℤ) • 𝟙 I

theorem ordinary_twice_zero : (ordinaryLeft.mapHomologicalComplex (ComplexShape.up ℤ)).map twice = 0 := by
  apply HomologicalComplex.hom_ext
  intro q
  change F.map ((SequentialDerivedAdjointComparison.limC (C := C)).map
    (((2 : ℤ) • 𝟙 I).f q)) = 0
  rw [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, Functor.map_zsmul, Functor.map_id]
  exact DerivedCoextensionDyadicData.coextension_twice_map_zero _

/-- The actual original composed native unit earns the zero left-derived
map; no additivity of a selected output functor is assumed. -/
theorem leftDerived_twice_zero : leftDerived.map (DerivedCategory.Q.map twice) = 0 := by
  haveI := SequentialDerivedAdjointModels.leftUnit_isIso (F := F) I
  apply (cancel_epi ((SequentialDerivedAdjointComparison.leftUnit (F := F)).app I)).1
  have h := (SequentialDerivedAdjointComparison.leftUnit (F := F)).naturality twice
  change DerivedCategory.Q.map ((ordinaryLeft.mapHomologicalComplex (ComplexShape.up ℤ)).map twice) ≫
      (SequentialDerivedAdjointComparison.leftUnit (F := F)).app I =
    (SequentialDerivedAdjointComparison.leftUnit (F := F)).app I ≫
      leftDerived.map (DerivedCategory.Q.map twice) at h
  rw [ordinary_twice_zero, Functor.map_zero, zero_comp] at h
  simpa only [comp_zero] using h.symm

/-- Naturality of the earned comparison gives the same zero actual map
on the other derived-limit order. -/
theorem rightDerived_twice_zero : rightDerived.map (DerivedCategory.Q.map twice) = 0 := by
  apply (cancel_epi comparisonMap).1
  have h := (SequentialDerivedAdjointComparison.comparison adj).hom.naturality
    (DerivedCategory.Q.map twice)
  rw [leftDerived_twice_zero, zero_comp] at h
  simpa only [comp_zero] using h.symm

example : (H.map (rightDerived.map (DerivedCategory.Q.map twice))).hom rightClass = 0 := by
  rw [rightDerived_twice_zero, H.map_zero] <;> rfl

example : (𝟙 (H.obj (rightDerived.obj (DerivedCategory.Q.obj I)))).hom rightClass ≠ 0 :=
  rightClass_ne_zero

end DerivedCoextensionConstantValue
