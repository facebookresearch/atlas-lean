/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.RestrictedCombinations

-- With no forbidden differences, the count is the binomial coefficient.
example : MetaMathlibExt.restrictedCombinationCount ∅ 3 2 = 3 := by decide

-- The 2-subsets of `{1, 2, 3, 4}` with no two elements differing by `2`.
example : MetaMathlibExt.restrictedCombinationCount {2} 4 2 = 4 := by decide

-- The same count as tilings of a `6`-board, shifted by the largest forbidden difference.
example : MetaMathlibExt.restrictedOverlapTilingCount {2} 6 2 = 4 := by decide

-- No two consecutive elements: the 2-subsets of `{1, 2, 3, 4}`.
example : MetaMathlibExt.restrictedCombinationCount {1} 4 2 = 3 := by decide

-- The empty tiling is the only tiling of the empty board.
example : MetaMathlibExt.restrictedOverlapTilingCount {1} 0 0 = 1 := by decide

-- The coefficient of `x ^ 2` on the left of the generating-function identity for `Q = {1}`:
-- the subsets of `{1}` with no two consecutive elements give `1 + y`.
example :
    PowerSeries.coeff 2 (PowerSeries.X ^ ({1} : Finset ℕ).sup id * PowerSeries.mk
      (fun n => ∑ k ∈ Finset.range (n + 1),
        (MetaMathlibExt.restrictedCombinationCount {1} n k : Polynomial ℤ) *
          Polynomial.X ^ k)) = 1 + Polynomial.X := by
  have h0 : MetaMathlibExt.restrictedCombinationCount {1} 1 0 = 1 := by decide
  have h1 : MetaMathlibExt.restrictedCombinationCount {1} 1 1 = 1 := by decide
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [show (({1} : Finset ℕ).sup id) = 1 by decide,
    show (1 : ℕ) ≤ 2 by decide, ↓reduceIte]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [h0, h1]

-- The coefficient of `x ^ 2` on the right of the generating-function identity for `Q = {1}`:
-- the tilings of a `2`-board with dominoes give `1 + y`.
example :
    PowerSeries.coeff 2 (PowerSeries.mk (fun n => ∑ k ∈ Finset.range (n + 1),
        (MetaMathlibExt.restrictedOverlapTilingCount {1} n k : Polynomial ℤ) *
          Polynomial.X ^ k) -
        ∑ n ∈ Finset.range (({1} : Finset ℕ).sup id), PowerSeries.X ^ n) =
      1 + Polynomial.X := by
  have h0 : MetaMathlibExt.restrictedOverlapTilingCount {1} 2 0 = 1 := by decide
  have h1 : MetaMathlibExt.restrictedOverlapTilingCount {1} 2 1 = 1 := by decide
  have h2 : MetaMathlibExt.restrictedOverlapTilingCount {1} 2 2 = 0 := by decide
  rw [map_sub, PowerSeries.coeff_mk]
  simp only [show (({1} : Finset ℕ).sup id) = 1 by decide, Finset.sum_range_one,
    pow_zero, PowerSeries.coeff_one, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [h0, h1, h2]

open MetaMathlibExt PowerSeries

-- No forbidden differences: the board is unshifted and two of three cells are chosen.
example : restrictedOverlapTilingCount ∅ 3 2 = 3 := by
  have h := (restrictedCombinationCount_eq_restrictedOverlapTilingCount ∅ 3 2).1
  simp only [Finset.sup_empty, bot_eq_zero, Nat.add_zero] at h
  rw [← h]
  decide

-- A 3-board has no tiling with three combs for the gap set {1}, even though
-- three is a summation index on the tiling side. Four is above both cutoffs.
example : restrictedOverlapTilingCount {1} 3 3 = 0 ∧
    restrictedOverlapTilingCount {1} 3 4 = 0 := by
  have h₃ := (restrictedCombinationCount_eq_restrictedOverlapTilingCount {1} 2 3).1
  have h₄ := (restrictedCombinationCount_eq_restrictedOverlapTilingCount {1} 2 4).1
  change restrictedCombinationCount {1} 2 3 = restrictedOverlapTilingCount {1} 3 3 at h₃
  change restrictedCombinationCount {1} 2 4 = restrictedOverlapTilingCount {1} 3 4 at h₄
  rw [← h₃, ← h₄]
  decide

-- The total is one tiling with no dominoes plus two tilings with one domino.
example : (∑ j ∈ Finset.range 4, restrictedOverlapTilingCount {1} 3 j) = 3 := by
  have h := (restrictedCombinationCount_eq_restrictedOverlapTilingCount {1} 2 0).2
  change restrictedCombinationTotal {1} 2 =
    ∑ j ∈ Finset.range 4, restrictedOverlapTilingCount {1} 3 j at h
  rw [← h]
  decide

-- The constant term counts the empty subset of the empty interval.
example : restrictedCombinationTotal {1, 4} 0 = 1 := by
  simpa using congrArg (constantCoeff (R := ℤ)) restrictedCombinationTotal_one_four_genFun

-- At length four the gap four cannot occur; at length five it excludes {1, 5}.
example : restrictedCombinationTotal {1, 4} 4 = 8 := by decide
example : ({1, 5} : Finset ℕ) ∉ restrictedCombinations {1, 4} 5 2 := by decide
example : restrictedCombinationTotal {1, 4} 5 = 11 := by decide

-- The degree-seven coefficient is the first beyond the numerator and uses the constant count.
example : restrictedCombinationTotal {1, 4} 7 = 25 := by
  let a := restrictedCombinationTotal {1, 4}
  let f : PowerSeries ℤ := mk fun n => (a n : ℤ)
  have h := congrArg (coeff (R := ℤ) 7) restrictedCombinationTotal_one_four_genFun
  change coeff 7 (f * _) = _ at h
  have h₅ : f * (2 * X ^ 5) = 2 * (f * X ^ 5) := mul_left_comm _ _ _
  norm_num [mul_add, mul_sub, h₅, coeff_succ_mul_X 6, coeff_mul_X_pow', coeff_one, coeff_X,
    coeff_X_pow, f] at h
  have hinit : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 4 = 8 ∧ a 6 = 17 := by
    decide
  obtain ⟨h0, h1, h2, h3, h4, h6⟩ := hinit
  rw [h0, h1, h2, h3, h4, h6] at h
  change a 7 = 25
  omega

-- At length five the gap five cannot occur. At length six it excludes three subsets:
-- {1, 6}, {1, 3, 6}, and {1, 4, 6}.
example : restrictedCombinationTotal {1, 5} 5 = 13 := by decide
example : ({1, 6} : Finset ℕ) ∉ restrictedCombinations {1, 5} 6 2 := by decide
example : restrictedCombinationTotal {1, 5} 6 = 18 := by decide

-- Degree ten is the first coefficient beyond the numerator and uses the constant count.
set_option maxRecDepth 2048 in
example : restrictedCombinationTotal {1, 5} 10 = 91 := by
  let a := restrictedCombinationTotal {1, 5}
  let f : PowerSeries ℤ := mk fun n => (a n : ℤ)
  have h := congrArg (coeff (R := ℤ) 10) restrictedCombinationTotal_one_five_genFun
  change coeff 10 (f * _) = _ at h
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow',
    coeff_one, coeff_X, coeff_X_pow, coeff_mk, f, coeff_ofNat_mul] at h
  change (a 10 : ℤ) - a 8 - a 7 - a 6 + a 5 - a 4 - a 3 - a 2 - a 0 = 0 at h
  have hinit : a 0 = 1 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 4 = 8 ∧ a 5 = 13 ∧ a 6 = 18 ∧
      a 7 = 28 ∧ a 8 = 41 := by decide
  obtain ⟨h0, h2, h3, h4, h5, h6, h7, h8⟩ := hinit
  rw [h0, h2, h3, h4, h5, h6, h7, h8] at h
  change a 10 = 91
  omega

-- The empty selection is the only way to choose positions on an empty board.
example : restrictedCombinationTotal ((Finset.Icc 1 3).erase 2) 0 = 1 := by
  rw [restrictedCombinationTotal_eq_card_filter]
  decide

-- The five selections are the empty set, the three singletons, and {1, 3}.
example : restrictedCombinationTotal ((Finset.Icc 1 3).erase 2) 3 = 5 := by
  rw [restrictedCombinationTotal_eq_card_filter]
  decide

-- An independent, finite enumeration for this example. The fuel bounds the list length.
private def smallLists : ℕ → ℕ → Finset (List ℕ)
  | 0, m => if m = 0 then {[]} else ∅
  | fuel + 1, m => if m = 0 then {[]} else
      (({1, 4, 6} : Finset ℕ).filter (· ≤ m)).biUnion
        (fun b => (smallLists fuel (m - b)).image (List.cons b))

private theorem mem_smallLists {fuel m : ℕ} {l : List ℕ} (hm : m ≤ fuel) :
    l ∈ smallLists fuel m ↔ l.sum = m ∧ ∀ b ∈ l, b ∈ ({1, 4, 6} : Finset ℕ) := by
  have pos {b : ℕ} (hb : b ∈ ({1, 4, 6} : Finset ℕ)) : 0 < b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    omega
  have hz (l : List ℕ) : l = [] ↔ l.sum = 0 ∧ ∀ b ∈ l, b ∈ ({1, 4, 6} : Finset ℕ) := by
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.cons_ne_nil, List.sum_cons, List.forall_mem_cons, false_iff]
      rintro ⟨h₁, h₂, _⟩
      have := pos h₂
      omega
  induction fuel generalizing m l with
  | zero =>
    obtain rfl : m = 0 := by omega
    simpa [smallLists] using hz l
  | succ fuel ih =>
    by_cases h : m = 0
    · subst m
      simpa [smallLists] using hz l
    simp only [smallLists, ite_eq_right h, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨b, ⟨hb, hbm⟩, t, ht, rfl⟩
      have hp := pos hb
      obtain ⟨hs, ha⟩ := (ih (m := m - b) (by omega)).mp ht
      exact ⟨by rw [List.sum_cons]; omega, List.forall_mem_cons.mpr ⟨hb, ha⟩⟩
    · cases l with
      | nil => simp [Ne.symm h]
      | cons b l =>
        simp only [List.sum_cons, List.forall_mem_cons]
        rintro ⟨hs, hb, ha⟩
        have hp := pos hb
        exact ⟨b, ⟨hb, by omega⟩, l, (ih (by omega)).mpr ⟨by omega, ha⟩, rfl⟩

-- On a board of size six the block lists are [1,1,1,1,1,1], [4,1,1], [1,4,1],
-- [1,1,4] and [6]. The last list encodes the nontrivial run at gap two.
example : Nat.card {c : Composition (3 + 3) //
    ∀ b ∈ c.blocks, b = 1 ∨ (3 + 1 ≤ b ∧ 2 ∣ b - (3 + 1))} = 5 := by
  have hpart (b : ℕ) (hb : b ≤ 6) :
      (b = 1 ∨ (3 + 1 ≤ b ∧ 2 ∣ b - (3 + 1))) ↔ b ∈ ({1, 4, 6} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.dvd_iff_mod_eq_zero]
    omega
  let e : {c : Composition (3 + 3) //
      ∀ b ∈ c.blocks, b = 1 ∨ (3 + 1 ≤ b ∧ 2 ∣ b - (3 + 1))} ≃ ↥(smallLists 6 6) :=
    { toFun := fun c => ⟨c.val.blocks, (mem_smallLists le_rfl).mpr
        ⟨c.val.blocks_sum, fun b hb => (hpart b (c.val.blocks_le hb)).mp (c.property b hb)⟩⟩
      invFun := fun l => by
        obtain ⟨hs, ha⟩ := (mem_smallLists le_rfl).mp l.property
        have hp {b : ℕ} (hb : b ∈ l.val) : 0 < b := by
          have h := ha b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          omega
        refine ⟨⟨l.val, hp, hs⟩, fun b hb => ?_⟩
        exact (hpart b (by
          have h := ha b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          omega)).mpr (ha b hb)
      left_inv := fun c => Subtype.ext (Composition.ext rfl)
      right_inv := fun l => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard]
  decide

example : restrictedCombinationTotal ((Finset.Icc 1 3).erase 2) 3 =
    Nat.card {c : Composition (3 + 3) //
      ∀ b ∈ c.blocks, b = 1 ∨ (3 + 1 ≤ b ∧ 2 ∣ b - (3 + 1))} :=
  restrictedCombinationTotal_Icc_erase_eq_card_compositions 2 3 3 (by decide) (by decide)
