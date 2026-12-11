/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.BalancedTreesMAST
import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

open Phylogenetics.BalancedMAST

example {X : Type} {h g : ℕ} (S : BalancedTree X h) (T : BalancedTree X g) (x : X) :
    Agrees S T {x} := by
  intro a ha b hb c _ hab
  simp only [Finset.mem_singleton] at ha hb
  exact (hab (ha.trans hb.symm)).elim

-- The first member has two leaves, both retained.
example : ∃ (X : Type) (F : Fintype X) (S T : BalancedTree X 1),
    @Fintype.card X F = 2 ∧ @mast X F _ _ S T = 2 := exists_exact_mast 1 (by decide)

-- Section 3's counterexample is k = 3 (height 11), not k = 4 (height 26).
example : ∃ (X : Type) (F : Fintype X) (S T : BalancedTree X 11),
    @Fintype.card X F = 2048 ∧ @mast X F _ _ S T = 32 ∧ (32 : ℝ) < Real.sqrt 2048 := by
  obtain ⟨X, F, S, T, hX, hM⟩ := exists_exact_mast 3 (by decide)
  exact ⟨X, F, S, T, hX, hM, (Real.lt_sqrt (by norm_num)).2 (by norm_num)⟩

example : ∃ (X : Type) (F : Fintype X) (S T : BalancedTree X 26),
    @Fintype.card X F = 67108864 ∧ @mast X F _ _ S T = 4096 := exists_exact_mast 4 (by decide)
