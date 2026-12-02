/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A sharper comparison bound for merge sort

The existing CSLib query program splits a list into contiguous halves, with the left half
one longer if necessary. We count comparison queries, not word-RAM instructions: the
bound below applies even if the oracle's answers do not describe an ordering.

## References

- P. Flajolet and M. Golin, *Mellin transforms and asymptotics: the mergesort recurrence*,
  Acta Informatica 31 (1994), pp. 673–696,
  <https://algo.inria.fr/flajolet/Publications/FlGo94.pdf>. See p. 675 for the merge toll
  and the split recurrence and p. 678, Theorem 1 and its proof, for the exact formula.
-/

open scoped BigOperators

namespace Cslib.Query

/-- Merging lists of lengths `p` and `q` takes at most `p + q - 1` queries, where
subtraction is in `ℕ`. As soon as either input is exhausted, the other needs no further
comparisons. No sortedness or consistency hypothesis is needed for this count. -/
public theorem merge_countQueries_le_length_sub_one {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (xs ys : List α) :
    (merge xs ys).countQueries oracle ≤ xs.length + ys.length - 1 := by
  induction xs generalizing ys with
  | nil =>
    rw [countQueries_merge_nil_left]
    exact Nat.zero_le _
  | cons x xs ih =>
    induction ys with
    | nil =>
      rw [countQueries_merge_nil_right]
      exact Nat.zero_le _
    | cons y ys ih' =>
      rw [countQueries_merge_cons_cons]
      split
      · have h := ih (y :: ys)
        simp only [List.length_cons] at h ⊢
        omega
      · simp only [List.length_cons] at ih' ⊢
        omega

/-- The sharp merge-sort comparison budget at length `n`: the sum of the ceiling binary
logarithms of `1, …, n`, zero at lengths zero and one. -/
@[expose] public def mergeSortComparisonBound (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, Nat.clog 2 (k + 1)

private theorem comparisonBound_succ (n : ℕ) :
    mergeSortComparisonBound (n + 1) = mergeSortComparisonBound n + Nat.clog 2 (n + 1) :=
  Finset.sum_range_succ _ _

/-- Above length one, the budget is the sum of the two half-budgets and `n - 1`.
The halves have lengths `⌈n/2⌉` and `⌊n/2⌋`, including for odd `n`. -/
public theorem mergeSortComparisonBound_split (n : ℕ) (hn : 2 ≤ n) :
    mergeSortComparisonBound n = mergeSortComparisonBound ((n + 1) / 2) +
      mergeSortComparisonBound (n / 2) + (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    change mergeSortComparisonBound (k + 2) = mergeSortComparisonBound ((k + 3) / 2) +
      mergeSortComparisonBound ((k + 2) / 2) + (k + 2 - 1) at ih
    have hs := comparisonBound_succ (k + 2)
    change mergeSortComparisonBound (k + 3) =
      mergeSortComparisonBound (k + 2) + Nat.clog 2 (k + 3) at hs
    have hc : Nat.clog 2 (k + 3) = Nat.clog 2 ((k + 4) / 2) + 1 := by
      simpa only [show k + 3 + 2 - 1 = k + 4 by omega] using
        (Nat.clog_of_one_lt (by decide : 1 < (2 : ℕ)) (by omega : 1 < k + 3))
    change mergeSortComparisonBound (k + 3) = mergeSortComparisonBound ((k + 4) / 2) +
      mergeSortComparisonBound ((k + 3) / 2) + (k + 3 - 1)
    by_cases hk : k % 2 = 0
    · have hl : (k + 4) / 2 = (k + 3) / 2 + 1 := by omega
      have hr : (k + 3) / 2 = (k + 2) / 2 := by omega
      rw [hl, comparisonBound_succ ((k + 3) / 2), hr] at ⊢
      rw [hl, hr] at hc
      rw [hr] at ih
      omega
    · have hl : (k + 4) / 2 = (k + 3) / 2 := by omega
      have hr : (k + 3) / 2 = (k + 2) / 2 + 1 := by omega
      -- Rewrite just the increment from the floor half, keeping the other half fixed.
      have h := comparisonBound_succ ((k + 2) / 2)
      rw [← hr] at h
      rw [← hl] at h
      omega

private theorem comparisonBound_add_pow (n : ℕ) (hn : 0 < n) :
    mergeSortComparisonBound n + 2 ^ Nat.clog 2 n = n * Nat.clog 2 n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      decide
    specialize ih (by omega)
    rw [comparisonBound_succ]
    by_cases h : 2 ^ Nat.clog 2 n = n
    · have hk : Nat.clog 2 (n + 1) = Nat.clog 2 n + 1 := by
        apply le_antisymm
        · apply (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ))).2
          rw [pow_succ, h]
          omega
        · exact (Nat.clog_lt_clog_succ_iff (by decide : 1 < (2 : ℕ))).2 h
      rw [hk, pow_succ, h, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    · have hk := (Nat.clog_eq_clog_succ_iff (by decide : 1 < (2 : ℕ))).2 h
      rw [← hk, Nat.add_mul, Nat.one_mul]
      omega

/-- At a positive length, the sum of ceiling binary logarithms is
`n * Nat.clog 2 n + 1 - 2 ^ Nat.clog 2 n`. -/
public theorem mergeSortComparisonBound_eq (n : ℕ) (hn : 0 < n) :
    mergeSortComparisonBound n = n * Nat.clog 2 n + 1 - 2 ^ Nat.clog 2 n := by
  have h := comparisonBound_add_pow n hn
  omega

/-- Replacing `2 ^ Nat.clog 2 n` by `n` gives a weaker estimate for every positive length.
It equals the sharp comparison budget exactly when the length is a power of two. -/
public theorem mergeSortComparisonBound_le_coarse (n : ℕ) (hn : 0 < n) :
    mergeSortComparisonBound n ≤ n * Nat.clog 2 n + 1 - n ∧
      (mergeSortComparisonBound n = n * Nat.clog 2 n + 1 - n ↔ ∃ k : ℕ, n = 2 ^ k) := by
  have h := comparisonBound_add_pow n hn
  have hn' := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) n
  refine ⟨by omega, ?_⟩
  constructor
  · intro he
    exact ⟨Nat.clog 2 n, by omega⟩
  · rintro ⟨k, rfl⟩
    rw [Nat.clog_pow 2 k (by decide)] at h ⊢
    omega

/-- Top-down merge sort on `n` inputs uses at most the sharp comparison budget
`mergeSortComparisonBound n`, for any oracle, even an inconsistent one. -/
public theorem mergeSort_countQueries_le_sharp {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (xs : List α) :
    (mergeSort xs).countQueries oracle ≤ mergeSortComparisonBound xs.length := by
  cases xs with
  | nil => rw [countQueries_mergeSort_nil]; exact Nat.zero_le _
  | cons x xs =>
    cases xs with
    | nil => rw [countQueries_mergeSort_singleton]; exact Nat.zero_le _
    | cons y zs =>
      have ih₁ := mergeSort_countQueries_le_sharp oracle (x :: y :: zs).split.1
      have ih₂ := mergeSort_countQueries_le_sharp oracle (x :: y :: zs).split.2
      have hm := merge_countQueries_le_length_sub_one oracle
        ((x :: y :: zs).split.1.mergeSort fun a b => oracle (.le a b))
        ((x :: y :: zs).split.2.mergeSort fun a b => oracle (.le a b))
      rw [List.length_mergeSort, List.length_mergeSort,
        List.split_fst_length_eq, List.split_snd_length_eq] at hm
      rw [List.split_fst_length_eq] at ih₁
      rw [List.split_snd_length_eq] at ih₂
      rw [countQueries_mergeSort_cons_cons, mergeSortComparisonBound_split _ (by simp)]
      omega
termination_by xs.length
decreasing_by
  all_goals simp only [List.split_fst_length_eq, List.split_snd_length_eq, List.length_cons]; omega

end Cslib.Query
