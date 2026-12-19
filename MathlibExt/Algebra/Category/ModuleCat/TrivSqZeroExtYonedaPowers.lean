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
# Powers of the degree-one Yoneda unit

For a commutative ring `k`, powers of the residue unit are defined by Ext composition,
starting with the identity class in degree zero. Their coefficient under the residue Ext
equivalence is `(-1)^(n.choose 2)`, equivalently `(-1)^(n*(n-1)/2)`.

The signed unit action gives the positive-degree representatives, and the degree-zero
formula follows from composition with the unit. If `k` is nontrivial, every power is
nonzero.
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

/-- The coefficient `(-1)^(n.choose 2)` of the `n`th power of the Yoneda unit. -/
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

/-- The base-ring coefficient module lifted to the carrier universe of the residue resolution. -/
abbrev unitCoefficient : ModuleCat.{max u v} k :=
  (ModuleCat.uliftFunctor.{v, u} k).obj (ModuleCat.of k k)

/-- Quotient restriction of the lifted base-ring coefficient module is the lifted residue module. -/
theorem unitCoefficient_residue : (residueFunctor k).obj (unitCoefficient.{u, v} k) = A := rfl

/-- The quotient map multiplied by the power phase satisfies the cocycle condition. -/
theorem yonedaPowerPhase_condition (n : ℕ) :
    differentialULift.{u, v} k ≫
        (scalarRegularMapULift.{u, v} k (yonedaPowerPhase k n) ≫
          quotientAugmentationULift.{u, v} k) = 0 := by
  rw [← scalarRegularMapULift_differential_assoc,
    differentialULift_comp_quotientAugmentationULift, comp_zero]

section ExtUniverse

variable [HasExt.{w} C]

/-- The powers of the degree-one Yoneda unit, with the identity class in degree zero. -/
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

/-- The positive-degree unit power is represented by the quotient map multiplied by its power
phase. -/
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

/-- The residue Ext equivalence reads a positive-degree unit power as its power phase. -/
theorem yonedaUnitPower_succ_readout (n : ℕ) :
    residueExtEquivOfHasExt k (unitCoefficient.{u, v} k) (n + 1)
        (yonedaUnitPower.{w, u, v} k (n + 1)) = ULift.up (yonedaPowerPhase k (n + 1)) := by
  rw [yonedaUnitPower_succ_extMk, residueExtEquivOfHasExt_extMk]
  change quotientAugmentationULift.{u, v} k
      (scalarRegularMapULift.{u, v} k (yonedaPowerPhase k (n + 1)) (ULift.up 1)) = _
  rw [scalarRegularMapULift_apply_one, quotientAugmentationULift_apply]
  simp only [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]

/-- In every nonnegative degree, the residue Ext equivalence reads the unit power as its power
phase. -/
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

/-- Every power of the degree-one Yoneda unit is nonzero over a nontrivial commutative ring. -/
theorem yonedaUnitPower_ne_zero [Nontrivial k] (n : ℕ) :
    yonedaUnitPower.{w, u, v} k n ≠ 0 := by
  intro h
  have hr := congrArg (residueExtEquivOfHasExt k (unitCoefficient.{u, v} k) n) h
  rw [yonedaUnitPower_readout, map_zero] at hr
  have hs : yonedaPowerPhase k n = 0 := congrArg ULift.down hr
  exact yonedaPowerPhase_ne_zero k n hs

end ExtUniverse

end ModuleCat.TrivSqZeroExtPeriodic
