/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TernaryDiagonalEntropy
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) :
    let H := fun z : ℝ => 3*negMulLog z+3*negMulLog (1-z)
    H x≤H (1/2) ∧ (H x=H (1/2) ↔ x=1/2) := by
  intro H; obtain ⟨m,hm,eq,best⟩ := (ternary_diagonal_entropy 1 1 1 1 1 1 (by norm_num)).2
    (by norm_num)
  have v := (best (1/2) (by constructor <;> norm_num)).2.2.mp (by norm_num)
  have z := best x (by simpa using hx); rw [←v] at z
  have z1 := z.1; have z2 := z.2.1; norm_num at z1 z2
  dsimp only [H]; constructor
  · linarith only [z1]
  · constructor
    · intro e; apply z2.mp; linarith only [e]
    · rintro rfl; rfl
