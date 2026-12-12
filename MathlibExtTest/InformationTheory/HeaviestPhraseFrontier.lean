/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HeaviestPhraseFrontier
import Mathlib.Tactic

open Finset InformationTheory

-- A breadth-first chain for decreasing index weights dominates *any* two positive
-- competitors, including the pair {4,5} that cannot be a set of internal prefixes.
example (w : ℕ → ℝ) (down : Antitone w) : w 4 + w 5 ≤ w 1 + w 2 := by
  let S := fun n : ℕ => Icc 1 n
  have grow n : S (n + 1) = insert (n + 1) (S n) := by
    ext i; simp [S, Nat.le_succ_iff_eq_or_le]; omega
  have cert := heaviest_phrase_frontier w (fun i _ => down (Nat.div_le_self i 2)) S
    (fun n => n + 1) (by simp [S]) grow
  have h := cert (by
    intro n
    refine ⟨⟨by omega, by simp [S], ?_⟩, ?_⟩
    · by_cases e : n = 0
      · simp [e]
      · right; simp only [S, mem_Icc]; omega
    · intro j hj; apply down
      obtain ⟨pos,out,_⟩ := hj
      simp only [S, mem_Icc] at out; omega) 2
  have cmp := (h.2.2 {4,5} (by decide) (by decide)).1
  have two : S 2 = {1,2} := by decide
  simpa [two, add_comm] using cmp
