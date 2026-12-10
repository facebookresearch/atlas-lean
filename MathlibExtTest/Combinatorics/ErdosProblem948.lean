/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ErdosProblem948
import Mathlib.Tactic.Push
import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Tests for Erdős Problem #948

We obtain single two-colorings that hit every color on nonempty finite sums of every
strictly increasing integer sequence below `2 * n + 1` or `2 * n - 1` infinitely often.
The bound `2 * n - 1` is negative at zero. The sequences `a n = n` and `a n = n - 2`
respectively satisfy the hypotheses at every index, so both tests are nonvacuous.

Erdos Problems #948, https://www.erdosproblems.com/948.
-/

namespace MathlibExtTest.Combinatorics.ErdosProblem948

open scoped BigOperators
open MathlibExt.Combinatorics.ErdosProblem948Wanted

private theorem two_colors :
    ∃ c : ℤ → Fin 2, ∀ a : ℕ → ℤ, StrictMono a →
      Set.Infinite {n : ℕ | a n < 2 * (n : ℤ) + 1} →
      ∀ col : Fin 2, ∃ S : Finset ℕ, S.Nonempty ∧ c (∑ i ∈ S, a i) = col := by
  classical
  by_contra! h
  apply Statement_refuted
  refine ⟨2, by decide, fun n ↦ 2 * (n : ℤ) + 1, ?_⟩
  intro c
  exact h c

private theorem two_colors_negative_bound :
    ∃ c : ℤ → Fin 2, ∀ a : ℕ → ℤ, StrictMono a →
      Set.Infinite {n : ℕ | a n < 2 * (n : ℤ) - 1} →
      ∀ col : Fin 2, ∃ S : Finset ℕ, S.Nonempty ∧ c (∑ i ∈ S, a i) = col := by
  classical
  by_contra! h
  apply Statement_refuted
  refine ⟨2, by decide, fun n ↦ 2 * (n : ℤ) - 1, ?_⟩
  intro c
  exact h c

example :
    (∃ c : ℤ → Fin 2, ∀ a : ℕ → ℤ, StrictMono a →
      Set.Infinite {n : ℕ | a n < 2 * (n : ℤ) + 1} →
      ∀ col : Fin 2, ∃ S : Finset ℕ, S.Nonempty ∧ c (∑ i ∈ S, a i) = col) ∧
    StrictMono (fun n : ℕ ↦ (n : ℤ)) ∧
    Set.Infinite {n : ℕ | (n : ℤ) < 2 * (n : ℤ) + 1} := by
  refine ⟨two_colors, ?_, ?_⟩
  · intro m n hmn
    exact Int.ofNat_lt.mpr hmn
  · have hset : {n : ℕ | (n : ℤ) < 2 * (n : ℤ) + 1} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      omega
    rw [hset]
    exact Set.infinite_univ

example :
    (∃ c : ℤ → Fin 2, ∀ a : ℕ → ℤ, StrictMono a →
      Set.Infinite {n : ℕ | a n < 2 * (n : ℤ) - 1} →
      ∀ col : Fin 2, ∃ S : Finset ℕ, S.Nonempty ∧ c (∑ i ∈ S, a i) = col) ∧
    StrictMono (fun n : ℕ ↦ (n : ℤ) - 2) ∧
    Set.Infinite {n : ℕ | (n : ℤ) - 2 < 2 * (n : ℤ) - 1} ∧
    2 * (0 : ℤ) - 1 < 0 := by
  refine ⟨two_colors_negative_bound, ?_, ?_, by decide⟩
  · intro m n hmn
    exact sub_lt_sub_right (Int.ofNat_lt.mpr hmn) 2
  · have hset : {n : ℕ | (n : ℤ) - 2 < 2 * (n : ℤ) - 1} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      omega
    rw [hset]
    exact Set.infinite_univ

end MathlibExtTest.Combinatorics.ErdosProblem948
