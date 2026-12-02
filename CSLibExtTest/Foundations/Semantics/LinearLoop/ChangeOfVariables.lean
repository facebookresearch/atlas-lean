/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LinearLoop.ChangeOfVariables
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Regression tests for changes of variables in homogeneous linear loops. -/

open Cslib.Semantics.LinearLoop
open scoped Matrix

private abbrev Step (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
    (x y : Fin 2 → ℝ) : Prop :=
  (∀ i, 0 < (B *ᵥ x) i) ∧ y = A *ᵥ x

private def exchange : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have h : P * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  exact ⟨P, P, h, h⟩

private abbrev sourceGuard : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

private theorem exchange_guard : sourceGuard * exchange.val = !![1, 0] := by
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [sourceGuard, exchange, Matrix.mul_apply, Fin.sum_univ_two]

private theorem terminates_if_next_guard_zero
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
    (h : ∀ x, (B *ᵥ (A *ᵥ x)) 0 = 0) : Relation.Terminating (Step A B) := by
  refine Relation.Terminating.iff_forall_sn.mpr fun x => Relation.SN.intro fun y hxy => ?_
  refine Relation.SN.intro fun z hyz => False.elim ((lt_irrefl (0 : ℝ)) ?_)
  simpa only [hxy.2, h] using hyz.1 0

-- (a,b) goes to (b,0) with the guard b > 0, so the guard is then false.
private theorem original_terminates : Relation.Terminating (Step !![0, 1; 0, 0] !![0, 1]) := by
  apply terminates_if_next_guard_zero
  intro x
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]

-- After exchanging coordinates, the update is (a,b) ↦ (0,a) and the guard is a > 0.
example : Relation.Terminating
    (Step (exchange.inv * !![0, 1; 0, 0] * exchange.val) (sourceGuard * exchange.val)) := by
  have hA : exchange.inv * !![0, 1; 0, 0] * exchange.val = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [exchange, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hA, exchange_guard]
  apply terminates_if_next_guard_zero
  intro x
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]

-- The loop (a,b) ↦ (a,2a), guarded by b > 0, repeats the state (1,2) forever.
private theorem original_diverges : ¬ Relation.SN (Step !![1, 0; 2, 0] !![0, 1]) ![1, 2] := by
  intro h
  refine (Relation.SN.iff_isEmpty_chain.mp h).false ⟨fun _ => ![1, 2], rfl, fun _ => ?_⟩
  constructor
  · intro i
    fin_cases i
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Independently check the swapped loop's witness: (2,1) repeats under (a,b) ↦ (2b,b).
example : ¬ Relation.SN
    (Step (exchange.inv * !![1, 0; 2, 0] * exchange.val) (sourceGuard * exchange.val)) ![2, 1] := by
  have hA : exchange.inv * !![1, 0; 2, 0] * exchange.val = !![0, 2; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [exchange, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hA, exchange_guard]
  intro h
  refine (Relation.SN.iff_isEmpty_chain.mp h).false ⟨fun _ => ![2, 1], rfl, fun _ => ?_⟩
  constructor
  · intro i
    fin_cases i
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- With no rows to test, even the zero state repeats under the zero update.
example : ¬ Relation.SN (fun x y : Fin 1 → ℝ =>
    (∀ i, 0 < ((0 : Matrix (Fin 0) (Fin 1) ℝ) *ᵥ x) i) ∧
      y = (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x) 0 := by
  intro h
  exact (Relation.SN.iff_isEmpty_chain.mp h).false
    ⟨fun _ => 0, rfl, fun _ => ⟨fun i => Fin.elim0 i, (Matrix.zero_mulVec _).symm⟩⟩

-- Clients can transport whole-loop termination and individual nontermination witnesses.
example : Relation.Terminating
    (Step (exchange.inv * !![0, 1; 0, 0] * exchange.val) (sourceGuard * exchange.val)) :=
  (terminating_iff_change_of_variables !![0, 1; 0, 0] !![0, 1] exchange).1.mp original_terminates

example : ¬ Relation.SN
    (Step (exchange.inv * !![1, 0; 2, 0] * exchange.val) (sourceGuard * exchange.val)) ![2, 1] := by
  intro h
  have hx : exchange.val *ᵥ (![2, 1] : Fin 2 → ℝ) = ![1, 2] := by
    funext i
    fin_cases i <;> norm_num [exchange, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have ht := (terminating_iff_change_of_variables !![1, 0; 2, 0] !![0, 1] exchange).2 ![2, 1]
  exact original_diverges (hx ▸ ht.mpr h)
