/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Lower density of relatively dense sets of naturals

If every large `n` is within distance `α > 0` of an element of `S ⊆ ℕ`, then the proportion of
`{1, …, n}` lying in `S` is eventually at least `1 / (2 ⌈α⌉ + 1) - ε`, for every `ε > 0`.

## Main declarations

* `Nat.eventually_le_card_filter_mem_Icc_div_of_forall_exists_near`
-/

@[expose] public section

open Finset Real

namespace Nat

open scoped Classical in
/-- If `S ⊆ ℕ` meets every window `[n - α, n + α]` for large `n`, then for every `ε > 0` the density of
`S` in `{1, …, n}` is eventually at least `1 / (2 ⌈α⌉ + 1) - ε`. -/
theorem eventually_le_card_filter_mem_Icc_div_of_forall_exists_near (α : ℝ) (hα : 0 < α) (S : Set ℕ)
    (hS : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ s ∈ S, |((s : ℝ) - (n : ℝ))| ≤ α) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, 1 ≤ N ∧
        ∀ n : ℕ, N ≤ n →
          (1 : ℝ) / (2 * (Nat.ceil α : ℝ) + 1) - ε ≤
            ((Finset.filter (fun m : ℕ => m ∈ S) (Finset.Icc 1 n)).card : ℝ) / (n : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := hS
  intro ε hε
  set t := Nat.ceil α with ht_def
  have ht_pos : 0 < t := Nat.ceil_pos.mpr hα
  have hα_le_t : α ≤ (↑t : ℝ) := Nat.le_ceil α
  have h2t1_pos : (0 : ℝ) < 2 * (↑t : ℝ) + 1 := by positivity
  have counting : ∀ n : ℕ, N₀ ≤ n →
      n + 1 - N₀ ≤ (2 * t + 1) * (filter (· ∈ S) (range (n + t + 1))).card := by
    intro n hn
    set SF := filter (· ∈ S) (range (n + t + 1))
    suffices h : Icc N₀ n ⊆ SF.biUnion (fun s => Icc (s - t) (s + t)) by
      have hcard : (Icc N₀ n).card = n + 1 - N₀ := Nat.card_Icc N₀ n
      rw [← hcard]
      calc (Icc N₀ n).card
          ≤ (SF.biUnion (fun s => Icc (s - t) (s + t))).card := card_le_card h
        _ ≤ ∑ s ∈ SF, (Icc (s - t) (s + t)).card := card_biUnion_le
        _ ≤ ∑ _ ∈ SF, (2 * t + 1) := by
            apply Finset.sum_le_sum; intro s _; rw [Nat.card_Icc]; omega
        _ = (2 * t + 1) * SF.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    intro m hm
    rw [mem_Icc] at hm
    obtain ⟨s, hs_mem, hs_dist⟩ := hN₀ m hm.1
    rw [mem_biUnion]
    refine ⟨s, ?_, ?_⟩
    · simp only [SF, mem_filter, mem_range]
      refine ⟨?_, hs_mem⟩
      have h1 : (↑s : ℝ) - ↑m ≤ α := (abs_le.mp hs_dist).2
      have h2 : (↑s : ℝ) ≤ ↑m + ↑t := by linarith
      have h3 : s ≤ m + t := by exact_mod_cast h2
      omega
    · rw [mem_Icc]
      refine ⟨?_, ?_⟩
      · have h1 : (↑s : ℝ) ≤ ↑m + ↑t := by linarith [(abs_le.mp hs_dist).2]
        have h3 : s ≤ m + t := by exact_mod_cast h1
        omega
      · have h1 : (↑m : ℝ) ≤ ↑s + ↑t := by linarith [(abs_le.mp hs_dist).1]
        exact_mod_cast h1
  have relate : ∀ n : ℕ, (filter (· ∈ S) (range (n + t + 1))).card ≤
      (filter (· ∈ S) (Icc 1 n)).card + t + 1 := by
    intro n
    have hsub : filter (· ∈ S) (range (n + t + 1)) ⊆
        filter (· ∈ S) (Icc 1 n) ∪ (range (n + t + 1) \ Icc 1 n) := by
      intro x hx
      simp only [mem_filter, mem_range] at hx
      by_cases h : x ∈ Icc 1 n
      · exact mem_union_left _ (mem_filter.mpr ⟨h, hx.2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_range.mpr hx.1, h⟩)
    calc (filter (· ∈ S) (range (n + t + 1))).card
        ≤ (filter (· ∈ S) (Icc 1 n) ∪ (range (n + t + 1) \ Icc 1 n)).card := card_le_card hsub
      _ ≤ (filter (· ∈ S) (Icc 1 n)).card + (range (n + t + 1) \ Icc 1 n).card :=
          card_union_le _ _
      _ ≤ (filter (· ∈ S) (Icc 1 n)).card + (t + 1) := by
          gcongr
          have h1 : range (n + t + 1) \ Icc 1 n ⊆ {0} ∪ Icc (n + 1) (n + t) := by
            intro x hx
            simp only [mem_sdiff, mem_range, mem_Icc, not_and_or, not_le] at hx
            simp only [mem_union, mem_singleton, mem_Icc]; omega
          calc (range (n + t + 1) \ Icc 1 n).card
              ≤ ({0} ∪ Icc (n + 1) (n + t)).card := card_le_card h1
            _ ≤ ({0} : Finset ℕ).card + (Icc (n + 1) (n + t)).card := card_union_le _ _
            _ = 1 + (n + t + 1 - (n + 1)) := by rw [card_singleton, Nat.card_Icc]
            _ = t + 1 := by omega
      _ = (filter (· ∈ S) (Icc 1 n)).card + t + 1 := by omega
  obtain ⟨M, hM⟩ := exists_nat_gt ((↑N₀ + (↑t + 1) * (2 * (↑t : ℝ) + 1)) / ((2 * ↑t + 1) * ε))
  set N := max (max M (N₀ + 1)) 1
  refine ⟨N, le_max_right _ _, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < (↑n : ℝ) := Nat.cast_pos.mpr (by omega : 0 < n)
  have hn_N0 : N₀ ≤ n := by omega
  have hn_M : M ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hcomb : n + 1 - N₀ ≤ (2 * t + 1) * ((filter (· ∈ S) (Icc 1 n)).card + t + 1) := by
    calc n + 1 - N₀ ≤ (2 * t + 1) * (filter (· ∈ S) (range (n + t + 1))).card := counting n hn_N0
      _ ≤ (2 * t + 1) * ((filter (· ∈ S) (Icc 1 n)).card + t + 1) :=
          Nat.mul_le_mul_left _ (relate n)
  set card := (filter (· ∈ S) (Icc 1 n)).card
  have hcomb_real : (↑n : ℝ) + 1 - ↑N₀ ≤ (2 * ↑t + 1) * (↑card + ↑t + 1) := by
    have h : (↑(n + 1 - N₀) : ℝ) ≤ (↑((2 * t + 1) * (card + t + 1)) : ℝ) :=
      Nat.cast_le.mpr hcomb
    rw [Nat.cast_sub (by omega : N₀ ≤ n + 1)] at h
    push_cast at h ⊢; linarith
  have hM_bound : (↑N₀ : ℝ) + (↑t + 1) * (2 * ↑t + 1) < (2 * ↑t + 1) * ε * ↑n := by
    have h1 := (div_lt_iff₀ (show (0:ℝ) < (2 * (↑t : ℝ) + 1) * ε from by positivity)).mp hM
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_M : (↑M : ℝ) ≤ ↑n)
      (show (0 : ℝ) ≤ (2 * (↑t : ℝ) + 1) * ε from by positivity)]
  suffices h : (1 - ε * (2 * (↑t : ℝ) + 1)) * ↑n ≤ (2 * ↑t + 1) * ↑card by
    have h1 : (1 - ε * (2 * (↑t : ℝ) + 1)) / (2 * ↑t + 1) ≤ (↑card : ℝ) / ↑n :=
      (div_le_div_iff₀ h2t1_pos hn_pos).mpr (by linarith)
    linarith [show (1 : ℝ) / (2 * ↑t + 1) - ε = (1 - ε * (2 * ↑t + 1)) / (2 * ↑t + 1) from by
      field_simp]
  nlinarith

end Nat
