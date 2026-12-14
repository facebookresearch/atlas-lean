/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupKnapsackProduct
import Mathlib.Algebra.Group.Basic

open GroupKnapsack

-- A single position cannot give two different powers of the same base at once.
example {G : Type*} [Group G] (g : G) (hg : g ≠ 1) :
    ¬ NatSolvable (fun _ : Fin 1 => (g, g)) (1, g) := by
  intro h
  obtain ⟨_, hl, hr⟩ := (natSolvable_prod_iff _ _ _ _).mp h
  exact hg (hr.symm.trans hl)

-- The same targets become solvable on separate identity-padded blocks, using 0 and 1.
example {G : Type*} [Group G] (g : G) :
    NatSolvable (blockProductBases (fun _ : Fin 1 => g) (fun _ : Fin 1 => g)) (1, g) := by
  apply (natSolvable_blockProduct_iff _ _ _ _).mpr
  exact ⟨⟨fun _ => 0, by simp [List.ofFn_succ]⟩, ⟨fun _ => 1, by simp [List.ofFn_succ]⟩⟩

-- Integer exponents in a paired instance can use a common negative power.
example {G H : Type*} [Group G] [Group H] (g : G) (h : H) :
    IntSolvable (fun _ : Fin 1 => (g, h)) (g⁻¹, h⁻¹) := by
  apply (intSolvable_prod_iff _ _ _ _).mpr
  exact ⟨fun _ => -1, by simp [List.ofFn_succ], by simp [List.ofFn_succ]⟩
