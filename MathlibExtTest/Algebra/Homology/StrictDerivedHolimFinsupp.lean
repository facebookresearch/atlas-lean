/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.InverseSystemDerivedCoefficients
public import MathlibExt.Algebra.Homology.SingleCoefficient
public import MathlibExtTest.Algebra.Homology.SequentialHolimFinsuppPhantoms
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# A finite-support failure of the actual strict-limit derived unit

The coefficient world is ModuleCat over 𝔽₂. The original prepend-zero
finite-support tower is placed in degree zero of the actual inverse-system
category. Native evaluation and the existing single-coefficient charts identify
its actual tower of complexes with the original degree-zero coefficient tower.

The already proved constant-e₀ phantom transports through that earned tower
isomorphism. Strict limit has zero H¹, while native holim contains this nonzero
class with zero image at every stage. Thus the actual strict-limit comparison
is not a quasi-isomorphism, and the actual bounded native derived unit is not
invertible. The original inverse-system degree is not lim-acyclic and the
system complex is not K-injective. Lower bounds alone do not discharge these
conditions; injectivity in the inverse-system category remains explicit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.InverseTower HomologicalComplex Opposite

namespace StrictDerivedHolimFinsupp

abbrev k := SequentialHolimFinsuppPhantoms.k
abbrev Sys := ℕᵒᵖ ⥤ ModuleCat.{0} k

local instance : EnoughInjectives Sys := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : HasDerivedCategory (ModuleCat.{0} k) := HasDerivedCategory.standard
local instance : HasDerivedCategory Sys := HasDerivedCategory.standard

/-- The actual complex in the inverse-system abelian category. -/
abbrev systemComplex (A : Sys) : CochainComplex Sys ℤ := (single Sys (ComplexShape.up ℤ) 0).obj A

/-- The actual tower chart is earned by native evaluation, rather than an
assumed holim or window-homology identification. -/
def towerIso (A : Sys) : InverseSystemInjectiveModels.tower (systemComplex A) ≅
    SequentialHolimFinsuppPhantoms.degreeZero A :=
  NatIso.ofComponents
    (fun n => SingleCoefficient.iso (ComplexShape.up ℤ) 0 ((evaluation ℕᵒᵖ (ModuleCat.{0} k)).obj n) A)
    (fun f => by
      apply HomologicalComplex.hom_ext
      intro i
      by_cases hi : i = 0
      · subst i
        apply (cancel_mono (singleObjXSelf (ComplexShape.up ℤ) 0 (A.obj _)).hom).1
        simp only [HomologicalComplex.comp_f, Category.assoc, single_map_f_self,
          Iso.inv_hom_id_assoc, SingleCoefficient.iso_hom_f_self,
          SingleCoefficient.iso_hom_f_self_assoc]
        exact (singleObjXSelf (ComplexShape.up ℤ) 0 A).hom.naturality f
      · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 (A.obj _) i hi).eq_of_tgt _ _)

/-- The same chart is natural in the original coefficient tower morphism. -/
@[reassoc]
theorem towerIso_naturality {A B : Sys} (a : A ⟶ B) :
    InverseSystemInjectiveModels.towerMap ((single Sys (ComplexShape.up ℤ) 0).map a) ≫
        (towerIso B).hom =
      (towerIso A).hom ≫ Functor.whiskerRight a (single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0) := by
  ext n
  exact SingleCoefficient.iso_hom_naturality (ComplexShape.up ℤ) 0
    ((evaluation ℕᵒᵖ (ModuleCat.{0} k)).obj n) a

/-- Native single-degree support gives an actual lower bound in the system category. -/
theorem systemComplex_isStrictlyGE (A : Sys) : (systemComplex A).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact isZero_single_obj_X (ComplexShape.up ℤ) 0 A i (by omega)

def bounded (A : Sys) : CochainComplex.Plus Sys :=
  ⟨systemComplex A, ⟨0, systemComplex_isStrictlyGE A⟩⟩

/-- The actual strict-limit complex has no degree-one coefficient object. -/
theorem strict_X_one_isZero (A : Sys) :
    IsZero ((InverseSystemInjectiveModels.strict (systemComplex A)).X 1) := by
  have hz := isZero_single_obj_X (ComplexShape.up ℤ) 0 A 1 (by decide)
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 ((lim (J := ℕᵒᵖ) (C := ModuleCat.{0} k)).obj ((systemComplex A).X 1)) = 0
  rw [← Functor.map_id, hz.eq_of_src (𝟙 _) 0, Functor.map_zero]

/-- Zero H¹ of strict limit is proved from its actual degree-one object. -/
theorem strict_homology_one_isZero (A : Sys) :
    IsZero ((InverseSystemInjectiveModels.strict (systemComplex A)).homology 1) :=
  ((InverseSystemInjectiveModels.strict (systemComplex A)).sc 1)
    .isZero_homology_of_isZero_X₂ (strict_X_one_isZero A)

abbrev A := SequentialDerivedConnectingFinsupp.kernelTower

/-- The original nonzero constant-e₀ phantom in the actual native system holim. -/
def phantom : (CochainComplex.sequentialHomotopyLimit
    (InverseSystemInjectiveModels.tower (systemComplex A))).homology 1 :=
  (homologyMap (CochainComplex.sequentialHomotopyLimitMap (towerIso A).inv) 1).hom
    SequentialHolimFinsuppPhantoms.phantom

/-- The actual native tower chart reads precisely the original phantom. -/
theorem phantom_read :
    (homologyMap (CochainComplex.sequentialHomotopyLimitMap (towerIso A).hom) 1).hom phantom =
      SequentialHolimFinsuppPhantoms.phantom := by
  change (homologyMap (CochainComplex.sequentialHomotopyLimitMap (towerIso A).inv) 1 ≫
    homologyMap (CochainComplex.sequentialHomotopyLimitMap (towerIso A).hom) 1).hom _ = _
  rw [← homologyMap_comp, ← CochainComplex.sequentialHomotopyLimitMap_comp,
    Iso.inv_hom_id, CochainComplex.sequentialHomotopyLimitMap_id, homologyMap_id]
  rfl

theorem phantom_ne_zero : phantom ≠ 0 := by
  intro h
  exact SequentialHolimFinsuppPhantoms.phantom_ne_zero (by rw [← phantom_read, h, map_zero])

/-- Every native stage still reads zero on this same nonzero class. -/
theorem phantom_stage_zero (n : ℕ) :
    (homologyMap (CochainComplex.SequentialHolimTriangles.stage
      (InverseSystemInjectiveModels.tower (systemComplex A)) n) 1).hom phantom = 0 := by
  have hz := isZero_single_obj_homology (ComplexShape.up ℤ) 0 (A.obj (op n)) 1 (by decide)
  have ht : IsZero (((InverseSystemInjectiveModels.tower (systemComplex A)).obj (op n)).homology 1) :=
    (Iso.isZero_iff ((homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℤ) 1).mapIso
      ((towerIso A).app (op n)))).mpr hz
  have hm : homologyMap (CochainComplex.SequentialHolimTriangles.stage
      (InverseSystemInjectiveModels.tower (systemComplex A)) n) 1 = 0 := ht.eq_of_tgt _ 0
  rw [hm]
  rfl

/-- The original strict-limit comparison cannot recover this native H¹ class. -/
theorem comparison_not_quasiIso :
    ¬ QuasiIso (InverseSystemInjectiveModels.comparison (systemComplex A)) := by
  intro h
  haveI := h
  have hf : homologyMap (InverseSystemInjectiveModels.comparison (systemComplex A)) 1 = 0 :=
    (strict_homology_one_isZero A).eq_of_src _ 0
  have hz := IsZero.of_epi_eq_zero _ hf
  haveI := ModuleCat.subsingleton_of_isZero hz
  exact phantom_ne_zero (Subsingleton.elim _ 0)

/-- The failure is visible at the actual native bounded right-derived unit. -/
theorem native_unit_not_isIso :
    ¬ IsIso ((InverseSystemDerivedHolimPlus.unit (C := ModuleCat.{0} k)).app (bounded A)) := by
  intro h
  exact comparison_not_quasiIso
    ((InverseSystemAcyclicComputations.unit_isIso_iff_comparison_quasiIso (bounded A)).mp h)

/-- The original degree-zero system fails the explicit lim-acyclic hypothesis. -/
theorem not_acyclicDegrees : ¬ InverseSystemAcyclicComputations.acyclicDegrees (systemComplex A) := by
  intro h
  have hz : IsZero (SequentialCoefficient.derivedOne.obj A) :=
    (Iso.isZero_iff (SequentialCoefficient.derivedOne.mapIso
      (singleObjXSelf (ComplexShape.up ℤ) 0 A))).mp (h 0)
  haveI := ModuleCat.subsingleton_of_isZero hz
  exact SequentialDerivedConnectingFinsupp.derivedClass_ne_zero (Subsingleton.elim _ 0)

/-- The bounded system complex is not K-injective in the inverse-system category. -/
theorem systemComplex_not_isKInjective : ¬ (systemComplex A).IsKInjective := by
  intro h
  haveI := h
  exact comparison_not_quasiIso
    (InverseSystemAcyclicComputations.comparison_quasiIso_of_isKInjective (bounded A))

/-- The actual diagonal still has nonzero phantom value after the earned chart. -/
theorem diagonal_phantom_nonzero :
    (homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (Functor.whiskerRight SequentialDerivedConnectingFinsupp.diagonalTowerMap
        (single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0))) 1).hom
        ((homologyMap (CochainComplex.sequentialHomotopyLimitMap (towerIso A).hom) 1).hom phantom) ≠ 0 := by
  rw [phantom_read]
  exact SequentialHolimFinsuppPhantoms.diagonal_phantom_ne_zero

/-- The same class has zero actual W-image after this original native chart. -/
theorem extension_phantom_zero :
    (homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (Functor.whiskerRight FinsuppShiftConnecting.inclusion
        (single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0))) 1).hom
        ((homologyMap (CochainComplex.sequentialHomotopyLimitMap (towerIso A).hom) 1).hom phantom) = 0 := by
  rw [phantom_read]
  exact SequentialHolimFinsuppPhantoms.extension_phantom_zero

end StrictDerivedHolimFinsupp
