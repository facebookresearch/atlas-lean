/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.GroupPowerProblem
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Int.Basic

/-! # Tests for the power problem of a finitely generated group -/

open Cslib.Decidability Cslib.Decidability.GroupPowerProblem
open MathlibExt.GroupTheory.WordProblemSolvableShared (WordProblemSolvable)

private def evalInt : FreeGroup (Fin 1) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd 1)

-- The inverse of an infinite-order generator is a negative, not a natural, power.
example : powerProblem evalInt ([(0, false)], [(0, true)]) := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨-1, ?_⟩
  simp [evalInt, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of]

-- Nonidentity words are not powers of the identity, even though they are powers of themselves.
example : powerProblem evalInt ([(0, true)], [(0, true)]) ∧
    ¬ powerProblem evalInt ([(0, true)], []) := by
  constructor
  · exact Subgroup.mem_zpowers_iff.mpr ⟨1, by simp⟩
  · simp [evalInt, FreeGroup.mk_eq_of]

-- One copy of the generator is not an integer power of two copies.
example : ¬ powerProblem evalInt ([(0, true)], [(0, true), (0, true)]) := by
  intro h
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp h
  have htwo : evalInt (FreeGroup.mk [(0, true), (0, true)]) = Multiplicative.ofAdd 2 := by
    change evalInt (FreeGroup.mk ([(0, true)] ++ [(0, true)])) = Multiplicative.ofAdd 2
    rw [← FreeGroup.mul_mk, map_mul]
    simp only [evalInt, FreeGroup.mk_eq_of, FreeGroup.lift_apply_of]
    rfl
  have hone : evalInt (FreeGroup.mk [(0, true)]) = Multiplicative.ofAdd 1 := by
    simp [evalInt, FreeGroup.mk_eq_of]
  change evalInt (FreeGroup.mk [(0, true), (0, true)]) ^ z = evalInt (FreeGroup.mk [(0, true)]) at hz
  rw [htwo, hone] at hz
  have hz' := congrArg Multiplicative.toAdd hz
  simp only [toAdd_zpow, toAdd_ofAdd, Int.zsmul_eq_mul] at hz'
  omega

private theorem trivialPowerProblem : PowerProblemSolvable (1 : FreeGroup (Fin 1) →* PUnit.{1}) := by
  refine tm2Decidable_iff_computablePred.mpr ?_
  have h : ComputablePred (fun _ : Word 1 × Word 1 ↦ True) :=
    ComputablePred.computable_iff.mpr ⟨fun _ ↦ true, Computable.const true, by simp⟩
  refine h.of_eq fun xy ↦ (iff_true_intro ?_).symm
  change _ ∈ Subgroup.zpowers ((1 : FreeGroup (Fin 1) →* PUnit.{1}) (FreeGroup.mk xy.2))
  exact Subgroup.mem_zpowers_iff.mpr ⟨0, Subsingleton.elim _ _⟩

-- An empty alphabet also generates the trivial group, so both choices give a decider.
example : PowerProblemSolvable (1 : FreeGroup (Fin 0) →* PUnit.{1}) :=
  (powerProblemSolvable_iff (φ := (1 : FreeGroup (Fin 1) →* PUnit.{1}))
    (ψ := (1 : FreeGroup (Fin 0) →* PUnit.{1}))
    (fun y ↦ ⟨1, Subsingleton.elim _ y⟩) (fun y ↦ ⟨1, Subsingleton.elim _ y⟩)).mp
    trivialPowerProblem

-- The same transfer also works without requiring surjectivity of the source evaluation.
example : PowerProblemSolvable (1 : FreeGroup (Fin 2) →* PUnit.{1}) :=
  trivialPowerProblem.of_surjective (fun y ↦ ⟨1, Subsingleton.elim _ y⟩)

-- The identity is an integer power of a nonidentity word, with exponent zero.
example : powerProblem evalInt ([], [(0, true)]) := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨0, ?_⟩
  simp [← FreeGroup.one_eq_mk]

example : WordProblemSolvable (1 : FreeGroup (Fin 1) →* PUnit.{1}) :=
  ComputablePred.computable_of_manyOneReducible
    ⟨fun x ↦ (x, []), Computable.id.pair (Computable.const []),
      fun x ↦ (powerProblem_nil_right (1 : FreeGroup (Fin 1) →* PUnit.{1}) x).symm⟩
    (tm2Decidable_iff_computablePred.mp trivialPowerProblem)
