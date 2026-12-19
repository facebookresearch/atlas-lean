/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedSizeSubsetAtom
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ∃ W : Finset (Fin 4) → ℝ, (∀ s,0≤W s) ∧ (∑ s,W s)=1 ∧
    (∀ s,s.card≠2 → W s=0) ∧ (∀ i,(∑ s with i∈s,W s)=1/2) ∧ W {0,1}=1/2 := by
  have opt := (fixed_size_subset_atom 2 (fun _ : Fin 4 => 1/2) (by intro; norm_num)
    (by norm_num) {0,1} (by decide)).1
  have val : univ.inf' univ_nonempty (fun i : Fin 4 =>
      if i∈({0,1}:Finset (Fin 4)) then (1/2:ℝ) else 1-1/2) = 1/2 := by
    apply le_antisymm
    · exact (inf'_le _ (mem_univ (0 : Fin 4))).trans_eq (by norm_num)
    · apply le_inf'; intro i _; split_ifs <;> norm_num
  rw [val] at opt; exact opt
