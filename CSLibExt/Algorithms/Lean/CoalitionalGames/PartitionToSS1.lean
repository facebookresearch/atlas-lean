/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CoalitionalGames.PositivePowerSubsetSum

@[expose] public section

/-!
# Matsui and Matsui's reduction from PARTITION to SS1 (instance map and its correctness)

SS1 (Matsui and Matsui 2001, §4): given nonnegative integers `w₁ ≥ ⋯ ≥ wₙ` and the strict-majority
quota `q = ⌊(∑ wᵢ) / 2⌋ + 1`, is the Shapley–Shubik power of player `n` positive? Their proof of
Theorem 3 (p. 309) maps a PARTITION instance `a₁, …, a_k` with even sum to the weights
`a₁, …, a_k, 1` and asks about the last player. This file proves that the map is correct.

## Main results

* `ss1Quota_ss1Weights`: for an even total `2 h` the strict-majority quota of `a ++ [1]` is
  `h + 1`.
* `ss1Weights_sorted`: nonincreasing positive `a` give nonincreasing weights `a ++ [1]`, so the
  smallest weight belongs to the player asked about, as in SS1.
* `shapleyFormula_ss1_pos_iff`: the last player has positive power in `[h + 1; a, 1]` exactly
  when some sublist of `a` sums to `h`, i.e. the PARTITION instance is a yes-instance.
* `positivePower_ss1_iff`: the same for the executable subset-sum decision `positivePower`.

## What this file does not do

This file proves the instance map only. `SS1Complexity` states SS1 as a canonical decision
problem and derives NP-hardness and "in P if and only if P = NP" from the repository's PARTITION
NP-completeness, conditional on two pending obligations: a polynomial-time machine for the map
and SS1's membership in NP, both about this repository's encoding. That SS1, as an abstract
decision problem, is NP-complete is Matsui and Matsui's Theorem 3, cited as literature; it does
not discharge those obligations. Whether P = NP is open (Cook's problem statement; Clay
Mathematics Institute, consulted 2026-12-04).

## References

* Yasuko Matsui and Tomomi Matsui, "NP-completeness for calculating power indices of weighted
  majority games", *Theoretical Computer Science* 263 (2001), 305–310, §4, problem SS1 and
  Theorem 3 with its proof (p. 309).
-/

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.WeightedVoting

/-- **The strict-majority quota** `⌊(∑ w) / 2⌋ + 1`. -/
def majorityQuota (w : List ℕ) : ℕ := w.sum / 2 + 1

theorem majorityQuota_pos (w : List ℕ) : 0 < majorityQuota w := Nat.succ_pos _

/-- **Matsui and Matsui's weights.** The PARTITION numbers followed by one voter of weight `1`. -/
def ss1Weights (a : List ℕ) : List ℕ := a ++ [1]

/-- **The player asked about**: the last one, of weight `1`. -/
def ss1Player (a : List ℕ) : Fin (ss1Weights a).length :=
  ⟨a.length, by simp [ss1Weights]⟩

/-- **The strict-majority quota of the reduced instance.** For a list `a` with even sum, the
strict-majority quota of `a ++ [1]` is `a.sum / 2 + 1`. -/
theorem ss1Quota_ss1Weights (a : List ℕ) (h : Even a.sum) :
    majorityQuota (ss1Weights a) = a.sum / 2 + 1 := by
  obtain ⟨m, hm⟩ := h
  simp [majorityQuota, ss1Weights, hm]
  omega

theorem get_ss1Player (a : List ℕ) : (ss1Weights a).get (ss1Player a) = 1 := by
  simp [ss1Weights, ss1Player]

/-- **The SS1 ordering holds.** If `a` is nonincreasing and every entry of `a` is at least `1`,
then `a ++ [1]` is nonincreasing. -/
theorem ss1Weights_sorted (a : List ℕ) (hs : a.Pairwise (· ≥ ·)) (hp : ∀ x ∈ a, 1 ≤ x) :
    (ss1Weights a).Pairwise (· ≥ ·) := by
  rw [ss1Weights, List.pairwise_append]
  exact ⟨hs, List.pairwise_singleton _ _, fun x hx y hy => by
    rw [List.mem_singleton] at hy
    exact hy ▸ hp x hx⟩

theorem otherWeights_ss1 (a : List ℕ) : otherWeights (ss1Weights a) (ss1Player a) = a := by
  rw [otherWeights_eq_eraseIdx]
  change (a ++ [1]).eraseIdx a.length = a
  rw [List.eraseIdx_append_of_length_le le_rfl]
  simp

/-- **Correctness of the reduction.** For a PARTITION instance `a` with even total `2 h`, the
last voter of Matsui and Matsui's game `[h + 1; a, 1]` has positive Shapley–Shubik power exactly
when some sublist of `a` sums to `h`. -/
theorem shapleyFormula_ss1_pos_iff (a : List ℕ) (h : Even a.sum) :
    0 < shapleyFormula (weightedGame (ss1Weights a).get (majorityQuota (ss1Weights a))
        (majorityQuota_pos _)) (ss1Player a) ↔
      ∃ ys : List ℕ, ys.Sublist a ∧ 2 * ys.sum = a.sum := by
  rw [shapleyFormula_weightedGame_pos_iff_exists_coalition, ss1Quota_ss1Weights a h,
    get_ss1Player]
  obtain ⟨m, hm⟩ := h
  have key : ∀ z : ℕ, (z < a.sum / 2 + 1 ∧ a.sum / 2 + 1 ≤ z + 1) ↔ 2 * z = a.sum := by
    intro z
    omega
  simp only [key]
  have := fun z => exists_sublist_otherWeights_iff (ss1Weights a) (ss1Player a) z
  rw [otherWeights_ss1] at this
  constructor
  · rintro ⟨S, hiS, hS⟩
    obtain ⟨ys, hys, hsum⟩ := (this _).2 ⟨S, hiS, rfl⟩
    exact ⟨ys, hys, hsum ▸ hS⟩
  · rintro ⟨ys, hys, hS⟩
    obtain ⟨S, hiS, hsum⟩ := (this _).1 ⟨ys, hys, rfl⟩
    exact ⟨S, hiS, hsum ▸ hS⟩

/-- **The subset-sum decision answers the reduced instance.** For a list `a` with even sum,
`positivePower` on the weights `a ++ [1]`, the strict-majority quota and the last player returns
`true` exactly when some sublist of `a` sums to half of `a`'s sum. -/
theorem positivePower_ss1_iff (a : List ℕ) (h : Even a.sum) :
    (positivePower (ss1Weights a) (majorityQuota (ss1Weights a)) (ss1Player a)).ret = true ↔
      ∃ ys : List ℕ, ys.Sublist a ∧ 2 * ys.sum = a.sum := by
  rw [positivePower_ret_iff _ _ (majorityQuota_pos _), shapleyFormula_ss1_pos_iff a h]

end Cslib.Algorithms.Lean.CoalitionalGames
