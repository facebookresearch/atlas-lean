/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.GroupOrderProblem
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic

/-! # Tests for the order and torsion problems of finitely generated groups -/

open Cslib.Decidability Cslib.Decidability.GroupOrderProblem
open MathlibExt.GroupTheory.WordProblemSolvableShared (WordProblemSolvable)

private def evalThree : FreeGroup (Fin 1) →* Multiplicative (ZMod 3) :=
  FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd 1)

private def evalInt : FreeGroup (Fin 1) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd 1)

-- An inverse letter in the finite group has order three, not just a finite-order flag.
example : wordOrder evalThree [(0, false)] = 3 := by
  change orderOf (evalThree (FreeGroup.mk [(0, false)])) = 3
  have h : evalThree (FreeGroup.mk [(0, false)]) = Multiplicative.ofAdd (-1) := by
    simp [evalThree, FreeGroup.mk_eq_inv_of]
  rw [h]
  refine orderOf_eq_prime ?_ ?_
  · change (3 : ℕ) • (-1 : ZMod 3) = 0
    decide
  · change (-1 : ZMod 3) ≠ 0
    decide

-- The same generator symbol in the infinite cyclic group has infinite order; the empty word
-- still has order one. This distinguishes the infinity sentinel from the identity code.
example : wordOrder evalInt [(0, true)] = 0 ∧ wordOrder evalInt [] = 1 := by
  constructor
  · apply orderOf_eq_zero
    intro h
    obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have ev : evalInt (FreeGroup.mk [(0, true)]) = Multiplicative.ofAdd 1 := by
      simp [evalInt, FreeGroup.mk_eq_of]
    rw [ev] at he
    have hh := congrArg Multiplicative.toAdd he
    change (k : ℤ) * 1 = 0 at hh
    omega
  · exact (wordOrder_eq_one_iff _ _).mpr (by simp [← FreeGroup.one_eq_mk])

private def trivialEval (n : ℕ) : FreeGroup (Fin n) →* PUnit.{1} := 1

private theorem trivialOrder : OrderProblemSolvable (trivialEval 1) := by
  refine (Computable.const (1 : ℕ)).of_eq fun w ↦ ?_
  exact (Subsingleton.orderOf_eq ((trivialEval 1) (FreeGroup.mk w))).symm

private theorem trivialEval_surjective (n : ℕ) : Function.Surjective (trivialEval n) :=
  fun y ↦ ⟨1, Subsingleton.elim _ y⟩

-- A group can have generating families of different lengths, including an empty one.
example : OrderProblemSolvable (trivialEval 0) :=
  (orderProblemSolvable_iff (hφ := trivialEval_surjective 0)
    (hψ := trivialEval_surjective 1)).mpr trivialOrder

-- The one-sided APIs do not require the source evaluation to be surjective.
example {G : Type} [Group G] (φ : FreeGroup (Fin 0) →* G) {ψ : FreeGroup (Fin 1) →* G}
    (hψ : Function.Surjective ψ) (h : OrderProblemSolvable ψ) :
    OrderProblemSolvable φ ∧ TorsionProblemSolvable φ :=
  ⟨h.of_surjective hψ, h.torsionProblemSolvable.of_surjective hψ⟩

-- Start with the two decision procedures, then compute orders via the converse.
example : OrderProblemSolvable (trivialEval 0) := by
  have hw : WordProblemSolvable (trivialEval 0) := by
    refine ComputablePred.computable_iff.mpr ⟨fun _ ↦ true, Computable.const true, ?_⟩
    funext w
    exact propext ⟨fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
  have ht : TorsionProblemSolvable (trivialEval 0) :=
    (torsionProblemSolvable_iff (hφ := trivialEval_surjective 0)
      (hψ := trivialEval_surjective 1)).mpr trivialOrder.torsionProblemSolvable
  exact ht.orderProblemSolvable hw
