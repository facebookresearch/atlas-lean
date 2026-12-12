/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.TrivSqZeroExtYonedaUnit
public import Mathlib.Data.Nat.Choose.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# Repeated powers of the same native Yoneda unit

Powers are defined by native Ext composition with the degree-one quotient
class, starting with the native identity in degree zero. Their actual
coefficient is `(-1)^(n.choose 2)`, equivalently `(-1)^(n*(n-1)/2)`.

The positive-degree representative formula is proved from the signed unit
action. The degree-zero readout follows from composition with the same
unit, rather than from a supplied model comparison. Over a nontrivial
commutative ring, every power is nonzero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe w u v

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k]

local notation "C" => ModuleCat.{max u v} (TrivSqZeroExt k k)
local notation "P" => projectiveResolutionULift.{u, v} k
local notation "A" => residueULift.{u, v} k

/-- The accumulated phase of repeated native unit composition. -/
def yonedaPowerPhase (n : ℕ) : k := (-1 : k) ^ n.choose 2

@[simp]
theorem yonedaPowerPhase_zero : yonedaPowerPhase k 0 = 1 := by simp [yonedaPowerPhase]

@[simp]
theorem yonedaPowerPhase_one : yonedaPowerPhase k 1 = 1 := by simp [yonedaPowerPhase]

theorem yonedaPowerPhase_succ (n : ℕ) :
    yonedaPowerPhase k (n + 1) = ((-1 : k) ^ n) * yonedaPowerPhase k n := by
  simp only [yonedaPowerPhase, Nat.choose_succ_succ', Nat.choose_one_right, pow_add]

theorem yonedaPowerPhase_triangle (n : ℕ) :
    yonedaPowerPhase k n = (-1 : k) ^ (n * (n - 1) / 2) := by
  rw [yonedaPowerPhase, Nat.choose_two_right]

theorem yonedaPowerPhase_mul_self (n : ℕ) : yonedaPowerPhase k n * yonedaPowerPhase k n = 1 := by
  rw [yonedaPowerPhase, ← mul_pow]
  simp

theorem yonedaPowerPhase_ne_zero [Nontrivial k] (n : ℕ) : yonedaPowerPhase k n ≠ 0 := by
  intro h
  have hs := yonedaPowerPhase_mul_self k n
  rw [h, zero_mul] at hs
  exact zero_ne_one hs

/-- The original residue coefficient object, lifted only to its actual module-category height. -/
abbrev unitCoefficient : ModuleCat.{max u v} k :=
  (ModuleCat.uliftFunctor.{v, u} k).obj (ModuleCat.of k k)

/-- Restriction and native module lift give the same original residue scalar action. -/
theorem unitCoefficient_residue : (residueFunctor k).obj (unitCoefficient.{u, v} k) = A := rfl

/-- The actual signed quotient representative remains a valid native cocycle. -/
theorem yonedaPowerPhase_condition (n : ℕ) :
    differentialULift.{u, v} k ≫
        (scalarRegularMapULift.{u, v} k (yonedaPowerPhase k n) ≫
          quotientAugmentationULift.{u, v} k) = 0 := by
  rw [← scalarRegularMapULift_differential_assoc,
    differentialULift_comp_quotientAugmentationULift, comp_zero]

section ExtUniverse

variable [HasExt.{w} C]

/-- These are repeated native products of the same unit, not inverse-defined classes. -/
def yonedaUnitPower.{w, u, v} : (n : ℕ) → Ext.{w} A A n :=
  Nat.rec (Ext.mk₀ (𝟙 A)) (fun n α => (yonedaUnit.{w, u, v} k).comp α (by omega))

@[simp]
theorem yonedaUnitPower_zero : yonedaUnitPower.{w, u, v} k 0 = Ext.mk₀ (𝟙 A) := rfl

theorem yonedaUnitPower_succ (n : ℕ) :
    yonedaUnitPower.{w, u, v} k (n + 1) =
      (yonedaUnit.{w, u, v} k).comp (yonedaUnitPower k n) (by omega) := rfl

@[simp]
theorem yonedaUnitPower_one : yonedaUnitPower.{w, u, v} k 1 = yonedaUnit k := by
  change (yonedaUnit.{w, u, v} k).comp (Ext.mk₀ (𝟙 A)) (by omega) = _
  exact Ext.comp_mk₀_id _

/-- Each positive power has its computed original native quotient representative. -/
theorem yonedaUnitPower_succ_extMk (n : ℕ) :
    yonedaUnitPower.{w, u, v} k (n + 1) =
      P.extMk (n := n + 1)
        (scalarRegularMapULift.{u, v} k (yonedaPowerPhase k (n + 1)) ≫
          quotientAugmentationULift.{u, v} k) (n + 2) rfl (by
            simpa only [projectiveResolutionULift_d] using yonedaPowerPhase_condition k (n + 1)) := by
  induction n with
  | zero =>
      rw [yonedaUnitPower_one, yonedaPowerPhase_one, scalarRegularMapULift_one,
        Category.id_comp]
      rfl
  | succ n ih =>
      rw [yonedaUnitPower_succ, ih, yonedaUnit_comp_extMk]
      congr 1
      rw [yonedaPowerPhase_succ, scalarRegularMapULift_mul, Category.assoc]

/-- The actual positive-power reader retains the accumulated scalar at the lifted unit. -/
theorem yonedaUnitPower_succ_readout (n : ℕ) :
    residueExtEquivOfHasExt k (unitCoefficient.{u, v} k) (n + 1)
        (yonedaUnitPower.{w, u, v} k (n + 1)) = ULift.up (yonedaPowerPhase k (n + 1)) := by
  rw [yonedaUnitPower_succ_extMk, residueExtEquivOfHasExt_extMk]
  change quotientAugmentationULift.{u, v} k
      (scalarRegularMapULift.{u, v} k (yonedaPowerPhase k (n + 1)) (ULift.up 1)) = _
  rw [scalarRegularMapULift_apply_one, quotientAugmentationULift_apply]
  simp only [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]

/-- All degrees, including zero, are read through actual unit composition and the native chart. -/
theorem yonedaUnitPower_readout (n : ℕ) :
    residueExtEquivOfHasExt k (unitCoefficient.{u, v} k) n
        (yonedaUnitPower.{w, u, v} k n) = ULift.up (yonedaPowerPhase k n) := by
  cases n with
  | zero =>
      have h := yonedaUnit_comp_readout k (unitCoefficient.{u, v} k) 0
        (yonedaUnitPower.{w, u, v} k 0)
      change residueExtEquivOfHasExt k (unitCoefficient.{u, v} k) 1
          (yonedaUnitPower.{w, u, v} k 1) =
        (1 : k) • residueExtEquivOfHasExt k (unitCoefficient.{u, v} k) 0
          (yonedaUnitPower.{w, u, v} k 0) at h
      rw [yonedaUnitPower_succ_readout, yonedaPowerPhase_one, one_smul] at h
      rw [yonedaPowerPhase_zero]
      exact h.symm
  | succ n => exact yonedaUnitPower_succ_readout k n

/-- Every actual native unit power is nonzero over a nontrivial commutative ring. -/
theorem yonedaUnitPower_ne_zero [Nontrivial k] (n : ℕ) :
    yonedaUnitPower.{w, u, v} k n ≠ 0 := by
  intro h
  have hr := congrArg (residueExtEquivOfHasExt k (unitCoefficient.{u, v} k) n) h
  rw [yonedaUnitPower_readout, map_zero] at hr
  have hs : yonedaPowerPhase k n = 0 := congrArg ULift.down hr
  exact yonedaPowerPhase_ne_zero k n hs

end ExtUniverse

end ModuleCat.TrivSqZeroExtPeriodic
