/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TrimmedScoreWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (N : ℕ) (hn : 2≤N) (s : Finset ℕ) (hs : s⊆range N) (size : s.card=2) (x : ℝ) :
    (1:ℝ)/2≤∑ i∈s,((i:ℝ)-x)^2 := by
  have order : Monotone (fun i : ℕ => (i:ℝ)) := by intro i j h; exact Nat.cast_le.mpr h
  obtain ⟨cut,_⟩ := trimmed_score_window _ order N 2 (by decide) hn
  obtain ⟨j,_,bound⟩ := cut s ⟨hs,size⟩ x
  apply le_trans _ bound
  change (1:ℝ)/2≤∑ i∈Ico j (j+2),((i:ℝ)-x)^2
  rw [sum_Ico_succ_top (by omega),sum_Ico_succ_top (by omega),Ico_self,sum_empty]
  push_cast; nlinarith only [sq_nonneg ((j:ℝ)+1/2-x)]
