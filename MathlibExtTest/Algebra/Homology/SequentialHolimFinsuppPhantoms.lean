/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialComplexDerivedEvaluation
public import MathlibExtTest.Algebra.Homology.SequentialDerivedConnectingFinsupp
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Explicit nonzero native holim classes invisible at every finite-support stage

The coefficient world is ModuleCat over 𝔽₂. Native single-degree homology
identifies each original coefficient tower with the H⁰ tower of its actual
degree-zero complexes. The derived-limit map of that earned isomorphism and
the actual native holim Milnor injection produce H¹ classes from actual R¹lim
classes. Monomorphy proves nonvanishing, while every actual stage H¹ is zero.

The original nonzero finite-support class gives an explicit phantom. The
actual native diagonal map has nonzero image, and the actual native inclusion
into the original W extension has zero image. These use the original towers,
maps and coefficient classes and the proved naturality of the native injection.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.InverseTower HomologicalComplex Opposite

namespace SequentialHolimFinsuppPhantoms

abbrev k := SequentialDerivedConnectingFinsupp.k

local instance : EnoughInjectives (ℕᵒᵖ ⥤ ModuleCat.{0} k) :=
  CategoryTheory.InverseTower.enoughInjectives_inverseTower

abbrev degreeZero (A : ℕᵒᵖ ⥤ ModuleCat.{0} k) := CochainComplex.degreeZeroTower A

/-- The actual H⁰ tower is the original coefficient tower under native
single-degree homology charts. -/
def hZeroIso (A : ℕᵒᵖ ⥤ ModuleCat.{0} k) :
    A ≅ sequentialHomologyTower (degreeZero A) 0 :=
  NatIso.ofComponents
    (fun n => (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (A.obj n)).symm)
    (fun f => (singleObjHomologySelfIso_inv_naturality (ComplexShape.up ℤ) 0 (A.map f)).symm)

@[reassoc]
theorem hZeroIso_naturality {A B : ℕᵒᵖ ⥤ ModuleCat.{0} k} (a : A ⟶ B) :
    a ≫ (hZeroIso B).hom = (hZeroIso A).hom ≫
      sequentialHomologyTowerMap (Functor.whiskerRight a
        (single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0)) 0 := by
  ext n
  exact (singleObjHomologySelfIso_inv_naturality (ComplexShape.up ℤ) 0 (a.app n)).symm

def transferred (A : ℕᵒᵖ ⥤ ModuleCat.{0} k) (x : SequentialCoefficient.derivedOne.obj A) :
    SequentialCoefficient.derivedOne.obj (sequentialHomologyTower (degreeZero A) 0) :=
  (SequentialCoefficient.derivedOne.map (hZeroIso A).hom).hom x

theorem transferred_ne_zero (A : ℕᵒᵖ ⥤ ModuleCat.{0} k)
    (x : SequentialCoefficient.derivedOne.obj A) (hx : x ≠ 0) : transferred A x ≠ 0 := by
  intro h
  have hi := congrArg (SequentialCoefficient.derivedOne.mapIso (hZeroIso A)).inv.hom h
  apply hx
  simpa only [transferred, ModuleCat.inv_hom_apply, map_zero] using hi

/-- The actual native Milnor injection produces a degree-one holim class. -/
def fromDerived (A : ℕᵒᵖ ⥤ ModuleCat.{0} k) (x : SequentialCoefficient.derivedOne.obj A) :
    (CochainComplex.sequentialHomotopyLimit (degreeZero A)).homology 1 :=
  (CochainComplex.SequentialHolimDerivedMilnor.injection (degreeZero A) 0 1 (by rfl)).hom
    (transferred A x)

theorem fromDerived_ne_zero (A : ℕᵒᵖ ⥤ ModuleCat.{0} k)
    (x : SequentialCoefficient.derivedOne.obj A) (hx : x ≠ 0) : fromDerived A x ≠ 0 := by
  intro h
  have hm : Function.Injective
      (CochainComplex.SequentialHolimDerivedMilnor.injection (degreeZero A) 0 1 (by rfl)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply transferred_ne_zero A x hx
  apply hm
  simpa only [fromDerived, map_zero] using h

/-- The class is invisible at every actual native stage cohomology map. -/
theorem fromDerived_stage_zero (A : ℕᵒᵖ ⥤ ModuleCat.{0} k)
    (x : SequentialCoefficient.derivedOne.obj A) (n : ℕ) :
    (homologyMap (CochainComplex.SequentialHolimTriangles.stage (degreeZero A) n) 1).hom
      (fromDerived A x) = 0 := by
  have hz : IsZero (((degreeZero A).obj (op n)).homology 1) :=
    isZero_single_obj_homology (ComplexShape.up ℤ) 0 (A.obj (op n)) 1 (by decide)
  have hm : homologyMap (CochainComplex.SequentialHolimTriangles.stage (degreeZero A) n) 1 = 0 :=
    hz.eq_of_tgt _ 0
  rw [hm]
  rfl

/-- Its actual native homology-limit edge is zero as well. -/
theorem fromDerived_edge_zero (A : ℕᵒᵖ ⥤ ModuleCat.{0} k)
    (x : SequentialCoefficient.derivedOne.obj A) :
    (CochainComplex.SequentialHolimDerivedMilnor.edge (degreeZero A) 0 1 (by rfl)).hom
      (fromDerived A x) = 0 := by
  change (CochainComplex.SequentialHolimDerivedMilnor.injection (degreeZero A) 0 1 (by rfl) ≫
    CochainComplex.SequentialHolimDerivedMilnor.edge (degreeZero A) 0 1 (by rfl)).hom
      (transferred A x) = 0
  rw [CochainComplex.SequentialHolimDerivedMilnor.injection_edge_zero]
  rfl

theorem transferred_map {A B : ℕᵒᵖ ⥤ ModuleCat.{0} k} (a : A ⟶ B)
    (x : SequentialCoefficient.derivedOne.obj A) :
    (SequentialCoefficient.derivedOne.map (sequentialHomologyTowerMap
        (Functor.whiskerRight a (single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0)) 0)).hom
      (transferred A x) = transferred B ((SequentialCoefficient.derivedOne.map a).hom x) := by
  change (SequentialCoefficient.derivedOne.map (hZeroIso A).hom ≫
      SequentialCoefficient.derivedOne.map (sequentialHomologyTowerMap
        (Functor.whiskerRight a (single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0)) 0)).hom x =
    (SequentialCoefficient.derivedOne.map a ≫ SequentialCoefficient.derivedOne.map (hZeroIso B).hom).hom x
  rw [← Functor.map_comp, ← Functor.map_comp, ← hZeroIso_naturality]

/-- Native holim functoriality agrees with the actual derived map on these
explicit classes, through the earned native Milnor injection. -/
theorem fromDerived_map {A B : ℕᵒᵖ ⥤ ModuleCat.{0} k} (a : A ⟶ B)
    (x : SequentialCoefficient.derivedOne.obj A) :
    (homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (Functor.whiskerRight a (single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0))) 1).hom
        (fromDerived A x) = fromDerived B ((SequentialCoefficient.derivedOne.map a).hom x) := by
  change (CochainComplex.SequentialHolimDerivedMilnor.injection (degreeZero A) 0 1 (by rfl) ≫
    homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (Functor.whiskerRight a (single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0))) 1).hom
        (transferred A x) = _
  rw [← CochainComplex.SequentialHolimDerivedMilnor.injection_naturality,
    ModuleCat.comp_apply, transferred_map]
  rfl

abbrev A := SequentialDerivedConnectingFinsupp.kernelTower

/-- The explicit nonzero phantom uses the original constant-e₀ actual R¹lim class. -/
def phantom := fromDerived A SequentialDerivedConnectingFinsupp.derivedClass

theorem phantom_ne_zero : phantom ≠ 0 :=
  fromDerived_ne_zero A _ SequentialDerivedConnectingFinsupp.derivedClass_ne_zero

theorem phantom_stage_zero (n : ℕ) :
    (homologyMap (CochainComplex.SequentialHolimTriangles.stage (degreeZero A) n) 1).hom phantom = 0 :=
  fromDerived_stage_zero A _ n

/-- The actual native diagonal has a genuinely nonzero phantom image. -/
theorem diagonal_phantom_ne_zero :
    (homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (Functor.whiskerRight SequentialDerivedConnectingFinsupp.diagonalTowerMap
        (single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0))) 1).hom phantom ≠ 0 := by
  rw [phantom, fromDerived_map]
  exact fromDerived_ne_zero SequentialDerivedConnectingFinsupp.pairKernelTower
    SequentialDerivedConnectingFinsupp.diagonalClass SequentialDerivedConnectingFinsupp.diagonalClass_ne_zero

/-- The actual native W inclusion has zero image on this same original class. -/
theorem extension_phantom_zero :
    (homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (Functor.whiskerRight FinsuppShiftConnecting.inclusion
        (single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0))) 1).hom phantom = 0 := by
  rw [phantom, fromDerived_map, SequentialDerivedConnectingFinsupp.derivedClass_extension_zero]
  simp only [fromDerived, transferred, map_zero]

end SequentialHolimFinsuppPhantoms
