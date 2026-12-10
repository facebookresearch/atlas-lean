/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.CoprimeDivisibleBlocks

open Cslib.Language

-- With no zeros, the quotient is integral for every nonempty word; only a single one
-- has coprime block lengths. These also test the empty word at n = 0.
example (n : ℕ) : List.replicate n true ∈ divisibleBlocks ↔ 0 < n := by
  simpa using (mem_divisibleBlocks (m := 0) (n := n))

example (n : ℕ) : List.replicate n true ∈ coprimeBlocks ↔ n = 1 := by
  simpa using (mem_coprimeBlocks (m := 0) (n := n))

-- With a zero denominator, even a zero numerator is excluded. Coprimality has no such guard.
example (m : ℕ) : List.replicate m false ∉ divisibleBlocks := by
  simpa using (mem_divisibleBlocks (m := m) (n := 0))

example (m : ℕ) : List.replicate m false ∈ coprimeBlocks ↔ m = 1 := by
  simpa using (mem_coprimeBlocks (m := m) (n := 0))

-- A proper multiple distinguishes divisibility from equality and fixes its direction.
example : List.replicate 6 false ++ List.replicate 3 true ∈ divisibleBlocks ∧
    List.replicate 6 false ++ List.replicate 3 true ∉ coprimeBlocks := by
  rw [mem_divisibleBlocks, mem_coprimeBlocks]
  decide

-- Coprimality is not divisibility (and integer quotient does not mean truncated division).
example : List.replicate 3 false ++ List.replicate 2 true ∈ coprimeBlocks ∧
    List.replicate 3 false ++ List.replicate 2 true ∉ divisibleBlocks := by
  rw [mem_coprimeBlocks, mem_divisibleBlocks]
  decide

-- The scrambled word 10 has the same counts as the accepted word 01, but not its block order.
private theorem reversed_pair_ne (m n : ℕ) :
    [true, false] ≠ List.replicate m false ++ List.replicate n true := by
  cases m with
  | zero => cases n with
    | zero => decide
    | succ n => cases n <;> simp [List.replicate_succ]
  | succ m => simp [List.replicate_succ]

example : [true, false] ∉ divisibleBlocks ∧ [true, false] ∉ coprimeBlocks := by
  constructor <;> rintro ⟨m, n, hw, _⟩ <;> exact reversed_pair_ne m n hw
