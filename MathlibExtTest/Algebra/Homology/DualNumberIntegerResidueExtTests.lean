/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.TrivSqZeroExtResidueExt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Integer residue Ext classes with torsion coefficients

The ground ring is `ℤ`, the algebra is `TrivSqZeroExt ℤ ℤ`, and the
coefficient module is `ZMod 4` with its quotient action. The lifted regular
projective resolution defines a native Ext class from the vector `1` in
every nonnegative degree, before any value comparison is applied.

The original coefficient map multiplying by three and the original residue
source map multiplying by two act through native Ext composition. Their
readouts are three and two, and their commuting composite reads two.
The coefficient module is not flat over the integer ground ring.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian
open scoped ModuleCat.Algebra

namespace ModuleCat.TrivSqZeroExtPeriodic.IntegerResidueExtClient

abbrev R := TrivSqZeroExt ℤ ℤ
abbrev C := ModuleCat.{0} R
abbrev coefficient : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)
abbrev residueSource : C := residueULift.{0, 0} ℤ
abbrev target : C := (residueFunctor.{0, 0} ℤ).obj coefficient
abbrev resolution : ProjectiveResolution residueSource := projectiveResolutionULift.{0, 0} ℤ

local instance : HasExt.{0} C := CategoryTheory.hasExt_of_enoughProjectives C

local notation "E" n => CategoryTheory.Abelian.Ext.{0} residueSource target n

/-- The quotient coefficient action kills the original square-zero generator. -/
theorem coefficient_epsilon_smul :
    (TrivSqZeroExt.inr (1 : ℤ) : R) • (1 : target) = 0 :=
  residueFunctor_epsilon_smul ℤ coefficient 1

/-- This coefficient module has genuine integer torsion and is not flat. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 4) := by
  intro h
  letI : Module.Flat ℤ (ZMod 4) := h
  have ht : Module.IsTorsionFree ℤ (ZMod 4) := inferInstance
  have hz := (Module.isTorsionFree_iff_smul_eq_zero.mp ht)
    (4 : ℤ) (1 : ZMod 4) (by decide)
  rcases hz with h₄ | h₁
  · exact (by decide : (4 : ℤ) ≠ 0) h₄
  · exact (by decide : (1 : ZMod 4) ≠ 0) h₁

/-- The actual term map is determined at the lifted regular generator. -/
def unitTerm (n : ℕ) : resolution.complex.X n ⟶ target :=
  (regularHomEquiv ℤ coefficient).symm (1 : ZMod 4)

theorem unitTerm_generator (n : ℕ) : unitTerm n (ULift.up (1 : R)) = (1 : ZMod 4) := by
  simp only [unitTerm, regularHomEquiv_symm_apply, ULift.down_up,
    TrivSqZeroExt.fst_one, one_smul]

/-- The native projective-resolution constructor is applied before the value isomorphism. -/
def unitClass (n : ℕ) : E n :=
  resolution.extMk (n := n) (unitTerm n) (n + 1) rfl (by
    rw [projectiveResolutionULift_d]
    exact differential_precompose_zero ℤ coefficient (unitTerm n))

theorem unitClass_eq_valueClass (n : ℕ) :
    unitClass n = residueValueClass.{0} ℤ coefficient n (1 : ZMod 4) := rfl

/-- Nonvanishing follows from the native class-zero criterion, independently of decoding. -/
theorem unitClass_ne_zero (n : ℕ) : unitClass n ≠ 0 := by
  intro h
  rw [unitClass_eq_valueClass, residueValueClass_eq_zero_iff] at h
  exact (by decide : (1 : ZMod 4) ≠ 0) h

def readout (n : ℕ) : E n → ZMod 4 := residueExtEquivOfHasExt.{0} ℤ coefficient n

/-- The actual native Ext class is detected by one in every degree. -/
theorem unitClass_readout (n : ℕ) : readout n (unitClass n) = 1 := by
  calc
    _ = regularHomEquiv ℤ coefficient (unitTerm n) :=
      residueExtEquivOfHasExt_extMk ℤ coefficient n (unitTerm n)
    _ = 1 := by simpa only [regularHomEquiv_apply] using unitTerm_generator n

def tripleCoefficient : coefficient ⟶ coefficient :=
  ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4))

theorem tripleCoefficient_apply (x : ZMod 4) : tripleCoefficient x = (3 : ℤ) • x := rfl

/-- Coefficient transport is the native target Yoneda map of the quotient-module morphism. -/
def coefficientTriple (n : ℕ) (α : E n) : E n :=
  α.comp (CategoryTheory.Abelian.Ext.mk₀ ((residueFunctor ℤ).map tripleCoefficient)) (add_zero n)

theorem coefficientTriple_readout (n : ℕ) (α : E n) :
    readout n (coefficientTriple n α) = (3 : ℤ) • readout n α := by
  simpa only [coefficientTriple, readout, tripleCoefficient_apply] using
    residueExtEquivOfHasExt_naturality ℤ tripleCoefficient n α

theorem coefficientTriple_unit_readout (n : ℕ) :
    readout n (coefficientTriple n (unitClass n)) = 3 := by
  rw [coefficientTriple_readout, unitClass_readout]
  decide

theorem coefficientTriple_unit_ne_unit (n : ℕ) : coefficientTriple n (unitClass n) ≠ unitClass n := by
  intro h
  have hd := congrArg (readout n) h
  rw [coefficientTriple_unit_readout, unitClass_readout] at hd
  exact (by decide : (3 : ZMod 4) ≠ 1) hd

def sourceDouble : residueSource ⟶ residueSource := scalarResidueMapULift.{0, 0} ℤ 2

theorem sourceDouble_generator :
    sourceDouble (ULift.up (1 : ℤ)) = ULift.up (2 : ℤ) := by
  simp only [sourceDouble, scalarResidueMapULift_apply, mul_one]

theorem sourceDouble_ne_id : sourceDouble ≠ 𝟙 residueSource := by
  intro h
  have hd := ConcreteCategory.congr_hom (C := C) h (ULift.up (1 : ℤ))
  rw [sourceDouble_generator] at hd
  change ULift.up (2 : ℤ) = ULift.up (1 : ℤ) at hd
  exact (by decide : (2 : ℤ) ≠ 1) (congrArg ULift.down hd)

/-- Source transport uses the literal scalar map and its native lifted resolution morphism. -/
def sourceDoubleAction (n : ℕ) (α : E n) : E n :=
  (CategoryTheory.Abelian.Ext.mk₀ sourceDouble).comp α (zero_add n)

theorem sourceDouble_readout (n : ℕ) (α : E n) :
    readout n (sourceDoubleAction n α) = (2 : ℤ) • readout n α := by
  simpa only [sourceDoubleAction, sourceDouble, readout] using
    residueExtEquivOfHasExt_sourceScalar ℤ coefficient 2 n α

theorem sourceDouble_unit_readout (n : ℕ) :
    readout n (sourceDoubleAction n (unitClass n)) = 2 := by
  rw [sourceDouble_readout, unitClass_readout]
  decide

theorem sourceDouble_unit_ne_unit (n : ℕ) : sourceDoubleAction n (unitClass n) ≠ unitClass n := by
  intro h
  have hd := congrArg (readout n) h
  rw [sourceDouble_unit_readout, unitClass_readout] at hd
  exact (by decide : (2 : ZMod 4) ≠ 1) hd

/-- The two original maps commute by native Ext associativity before their values are read. -/
theorem source_coefficient_commute (n : ℕ) (α : E n) :
    coefficientTriple n (sourceDoubleAction n α) =
      sourceDoubleAction n (coefficientTriple n α) :=
  CategoryTheory.Abelian.Ext.comp_assoc_of_third_deg_zero
    (CategoryTheory.Abelian.Ext.mk₀ sourceDouble) α
    (CategoryTheory.Abelian.Ext.mk₀ ((residueFunctor ℤ).map tripleCoefficient)) (zero_add n)

theorem composite_unit_readout (n : ℕ) :
    readout n (coefficientTriple n (sourceDoubleAction n (unitClass n))) = 2 := by
  rw [coefficientTriple_readout, sourceDouble_readout, unitClass_readout]
  decide

theorem composite_unit_ne_unit (n : ℕ) :
    coefficientTriple n (sourceDoubleAction n (unitClass n)) ≠ unitClass n := by
  intro h
  have hd := congrArg (readout n) h
  rw [composite_unit_readout, unitClass_readout] at hd
  exact (by decide : (2 : ZMod 4) ≠ 1) hd

theorem composite_unit_ne_zero (n : ℕ) :
    coefficientTriple n (sourceDoubleAction n (unitClass n)) ≠ 0 := by
  intro h
  have hd := congrArg (readout n) h
  rw [composite_unit_readout] at hd
  change (2 : ZMod 4) = residueExtEquivOfHasExt.{0} ℤ coefficient n 0 at hd
  rw [map_zero] at hd
  exact (by decide : (2 : ZMod 4) ≠ 0) hd

end ModuleCat.TrivSqZeroExtPeriodic.IntegerResidueExtClient
