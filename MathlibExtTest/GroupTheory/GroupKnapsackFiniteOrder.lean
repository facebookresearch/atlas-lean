/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupKnapsackFiniteOrder
import Mathlib.Algebra.Group.Basic

open GroupKnapsack

-- Period two replaces both negative exponents without swapping the two bases.
example {G : Type*} [Group G] (g h : G) (hg : g ^ (2 : ℕ) = 1) (hh : h ^ (2 : ℕ) = 1) :
    NatSolvable (Fin.cases g fun _ : Fin 1 => h) (g⁻¹ * h⁻¹) := by
  let bases : Fin 2 → G := Fin.cases g fun _ : Fin 1 => h
  have hp : ∀ i, bases i ^ (2 : ℕ) = 1 := by
    intro i
    exact Fin.cases hg (fun _ => hh) i
  apply (intSolvable_iff_natSolvable_of_periods bases _ (fun _ => 2) (fun _ => by decide) hp).mp
  refine ⟨fun _ => -1, ?_⟩
  simp [bases, List.ofFn_succ]

-- A period can be given for each position without requiring an inhabited index type.
example {G : Type*} [Group G] (target : G) :
    IntSolvable (n := 0) (fun _ => (1 : G)) target ↔ target = 1 := by
  rw [intSolvable_iff_bounded_periods _ _ (fun _ => 1) (fun _ => by decide) (fun _ => by simp)]
  constructor
  · rintro ⟨_, hx⟩
    simpa only [List.ofFn_zero, List.prod_nil] using hx.symm
  · rintro rfl
    exact ⟨fun i => Fin.elim0 i, rfl⟩
