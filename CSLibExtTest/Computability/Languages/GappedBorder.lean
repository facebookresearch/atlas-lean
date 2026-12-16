/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.GappedBorder

open Language

-- Two touching copies do not provide the required gap, no matter how long the runs are.
example (n : ℕ) : (List.replicate n false ++ [true]) ++ (List.replicate n false ++ [true])
    ∉ gappedBorder := fun h ↦ (lt_irrefl n) ((two_marked_runs_mem_gappedBorder_iff n n).1 h)

-- Any member of the reversed version has an ordinary border of length one.
example : gappedReverseBorder ≤ gappedBorder := by
  intro s hs
  obtain ⟨b, y, hy, rfl⟩ := mem_gappedReverseBorder_iff.mp hs
  exact ⟨[b], y, by simp, hy, rfl⟩

-- The converse fails on a whole family: equal multi-letter borders need not give equal endpoints.
example (i j : ℕ) (hij : i + 1 < j) :
    let s := (List.replicate (i + 1) false ++ [true]) ++ (List.replicate j false ++ [true])
    s ∈ gappedBorder ∧ s ∉ gappedReverseBorder := by
  dsimp only
  refine ⟨(two_marked_runs_mem_gappedBorder_iff _ _).2 hij, fun hs ↦ ?_⟩
  obtain ⟨b, y, _, heq⟩ := mem_gappedReverseBorder_iff.mp hs
  have hb := congrArg List.head? heq
  simp [List.replicate_succ] at hb
  subst b
  change _ = (false :: y) ++ [false] at heq
  have hlast := congrArg List.getLast? heq
  simp only [← List.append_assoc, List.getLast?_concat, Option.some.injEq] at hlast
  contradiction

-- A single bit at either end is not sufficient without a middle letter.
example (b : Bool) : [b, b] ∉ gappedReverseBorder := by
  intro h
  obtain ⟨_, y, hy, heq⟩ := mem_gappedReverseBorder_iff.mp h
  have hlen := congrArg List.length heq
  simp at hlen
  exact hy hlen
