/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupKnapsackEquation
import Mathlib.Algebra.Group.Basic

open GroupKnapsack

-- The encoding leaves the powers in the order of the original two bases.
example {G : Type*} [Group G] (g h : G) :
    ExponentSystemSolvable [knapsackEquation (Fin.cases g fun _ : Fin 1 => h) (g * h) id] := by
  apply (natSolvable_iff_singleton_equation _ _).mp
  exact ⟨fun _ => 1, by simp [List.ofFn_succ]⟩

-- Two instances can share a base while choosing zero and one as separate exponents.
example {G : Type*} [Group G] (g : G) :
    ExponentSystemSolvable (knapsackEquations (fun _ : Fin 2 => 1) (fun _ _ => g)
      (Fin.cases 1 fun _ : Fin 1 => g)) := by
  apply (exponentSystemSolvable_knapsackEquations_iff _ _ _).mpr
  refine Fin.cases ?_ (fun _ => ?_)
  · exact ⟨fun _ => 0, by simp [List.ofFn_succ]⟩
  · exact ⟨fun _ => 1, by simp [List.ofFn_succ]⟩

-- With no input positions, the encoded equation can reach only the identity.
example {G : Type*} [Group G] (target : G) :
    ExponentSystemSolvable [knapsackEquation (n := 0) (fun _ => (1 : G)) target id] ↔
      target = 1 := by
  rw [← natSolvable_iff_singleton_equation]
  constructor
  · rintro ⟨_, hx⟩
    simpa only [List.ofFn_zero, List.prod_nil] using hx.symm
  · rintro rfl
    exact ⟨fun i => Fin.elim0 i, rfl⟩
