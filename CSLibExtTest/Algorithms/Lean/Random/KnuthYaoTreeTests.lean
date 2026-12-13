/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.KnuthYaoTree

@[expose] public section

/-!
# Tests for the Knuth–Yao sampling tree

* For the distribution on `Bool` with `p(true) = 2/3` and `p(false) = 1/3`, whose binary digits
  are `2/3 = 0.1010…` and `1/3 = 0.0101…`: the tree has a leaf `true` at depth `1` and none
  `false` there, a leaf `false` at depth `2` and none `true` there; it outputs `true` within one
  flip with probability `1/2` and `false` within two flips with probability `1/4`, and it
  outputs `true` with probability `2/3` in all; the first binary digit of `2/3` is `1`.
* For a fair coin, the expected number of flips is `1`.
* For a point mass, the tree stops at the root: one leaf at depth `0` and no flips on average.
-/

open MeasureTheory ProbabilityTheory Cslib.Algorithms.Lean.Sampling
open scoped ENNReal NNReal

namespace CSLibExtTest.Algorithms.Lean.Random.KnuthYaoTree

local notation "fair" => (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)

-- The distribution on `Bool` with `p(true) = 2/3` and `p(false) = 1/3`.
private noncomputable def twoThirds : PMF Bool :=
  PMF.ofFintype (fun b => if b then 2 / 3 else 1 / 3) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [ENNReal.div_add_div_same, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)])

private theorem twoThirds_true : (twoThirds true).toReal = 2 / 3 := by
  simp [twoThirds]

private theorem twoThirds_false : (twoThirds false).toReal = 1 / 3 := by
  simp [twoThirds]

private theorem floor_eq {x : ℝ} {n : ℕ} (h₁ : (n : ℝ) ≤ x) (h₂ : x < n + 1) : ⌊x⌋₊ = n :=
  (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans h₁)).mpr ⟨h₁, h₂⟩

/-- `true` has a leaf at depth `1`, since `⌊2 · 2/3⌋ = 1` is odd. -/
example : {w : Fin 1 → Bool | (knuthYaoTree twoThirds).1.eval (List.ofFn w) = some true ∧
    ∀ j < 1, (knuthYaoTree twoThirds).1.eval ((List.ofFn w).take j) = none}.ncard = 1 := by
  rw [(knuthYaoTree twoThirds).2.1 1 true, twoThirds_true,
    floor_eq (n := 1) (by norm_num) (by norm_num)]

/-- `false` has no leaf at depth `1`, since `⌊2 · 1/3⌋ = 0` is even. -/
example : {w : Fin 1 → Bool | (knuthYaoTree twoThirds).1.eval (List.ofFn w) = some false ∧
    ∀ j < 1, (knuthYaoTree twoThirds).1.eval ((List.ofFn w).take j) = none}.ncard = 0 := by
  rw [(knuthYaoTree twoThirds).2.1 1 false, twoThirds_false,
    floor_eq (n := 0) (by norm_num) (by norm_num)]

/-- `false` has a leaf at depth `2`, since `⌊4 · 1/3⌋ = 1` is odd. -/
example : {w : Fin 2 → Bool | (knuthYaoTree twoThirds).1.eval (List.ofFn w) = some false ∧
    ∀ j < 2, (knuthYaoTree twoThirds).1.eval ((List.ofFn w).take j) = none}.ncard = 1 := by
  rw [(knuthYaoTree twoThirds).2.1 2 false, twoThirds_false,
    floor_eq (n := 1) (by norm_num) (by norm_num)]

/-- `true` has no leaf at depth `2`, since `⌊4 · 2/3⌋ = 2` is even. -/
example : {w : Fin 2 → Bool | (knuthYaoTree twoThirds).1.eval (List.ofFn w) = some true ∧
    ∀ j < 2, (knuthYaoTree twoThirds).1.eval ((List.ofFn w).take j) = none}.ncard = 0 := by
  rw [(knuthYaoTree twoThirds).2.1 2 true, twoThirds_true,
    floor_eq (n := 2) (by norm_num) (by norm_num)]

/-- The tree outputs `true` within one flip with probability `⌊2 · 2/3⌋ / 2 = 1/2`. -/
example : (knuthYaoTree twoThirds).1.prefixMass fair 1 (some true) = ENNReal.ofReal (1 / 2) := by
  rw [(knuthYaoTree twoThirds).2.2.2.2.1 1 true, twoThirds_true,
    floor_eq (n := 1) (by norm_num) (by norm_num)]
  norm_num

/-- The tree outputs `false` within two flips with probability `⌊4 · 1/3⌋ / 4 = 1/4`. -/
example : (knuthYaoTree twoThirds).1.prefixMass fair 2 (some false) = ENNReal.ofReal (1 / 4) := by
  rw [(knuthYaoTree twoThirds).2.2.2.2.1 2 false, twoThirds_false,
    floor_eq (n := 1) (by norm_num) (by norm_num)]
  norm_num

/-- The first binary digit of `2/3` is `1`, since `⌊2 · 2/3⌋ = 1` is odd. -/
example : (Real.digits (2 / 3 : ℝ) 2 0 : ℕ) = 1 := by
  rw [← twoThirds_true, ← (knuthYaoTree twoThirds).2.2.2.1 0 true, twoThirds_true,
    floor_eq (n := 1) (by norm_num) (by norm_num)]

/-- In all, the tree outputs `true` with probability `2/3`. -/
example : (knuthYaoTree twoThirds).1.outputMass fair true = ENNReal.ofReal (2 / 3) := by
  rw [(knuthYaoTree twoThirds).2.2.2.2.2.1 true, ← twoThirds_true,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

-- The fair coin.
private noncomputable def fairCoin : PMF Bool := PMF.uniformFintype Bool

private theorem fairCoin_apply (b : Bool) : (fairCoin b).toReal = 1 / 2 := by
  simp [fairCoin, PMF.uniformFintype_apply]

private theorem tsum_truncation_half :
    ∑' n : ℕ, ((1 : ℝ) / 2 - ⌊(2 : ℝ) ^ n * (1 / 2)⌋₊ / 2 ^ n) = 1 / 2 := by
  rw [tsum_eq_single 0]
  · rw [floor_eq (n := 0) (by norm_num) (by norm_num)]
    norm_num
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h : (2 : ℝ) ^ (m + 1) * (1 / 2) = ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      ring
    rw [h, Nat.floor_natCast]
    push_cast
    field_simp
    ring

/-- A fair coin is sampled with one flip on average. -/
example : (knuthYaoTree fairCoin).1.expectedCost fair (fun _ => 1) = 1 := by
  rw [(knuthYaoTree fairCoin).2.2.2.2.2.2, Fintype.sum_bool, fairCoin_apply, fairCoin_apply,
    tsum_truncation_half]
  norm_num

/-- The tree of a point mass has one leaf at depth `0`. -/
example (a : Bool) : {w : Fin 0 → Bool | (knuthYaoTree (PMF.pure a)).1.eval (List.ofFn w) = some a ∧
    ∀ j < 0, (knuthYaoTree (PMF.pure a)).1.eval ((List.ofFn w).take j) = none}.ncard = 1 := by
  rw [(knuthYaoTree (PMF.pure a)).2.1 0 a]
  simp

/-- The tree of a point mass reads no flips on average. -/
example (a : Bool) : (knuthYaoTree (PMF.pure a)).1.expectedCost fair (fun _ => 1) = 0 := by
  rw [(knuthYaoTree (PMF.pure a)).2.2.2.2.2.2]
  have h : ∀ b n,
      (PMF.pure a b).toReal - ⌊(2 : ℝ) ^ n * (PMF.pure a b).toReal⌋₊ / 2 ^ n = 0 := by
    intro b n
    by_cases hb : b = a
    · subst hb
      have h1 : (PMF.pure b b).toReal = 1 := by simp
      rw [h1, mul_one, show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast,
        div_self (by positivity), sub_self]
    · simp [PMF.pure_apply, hb]
  have h' : ∀ b, ∑' n : ℕ,
      ((PMF.pure a b).toReal - ⌊(2 : ℝ) ^ n * (PMF.pure a b).toReal⌋₊ / 2 ^ n) = 0 := by
    intro b
    simp_rw [h b]
    exact tsum_zero
  simp only [h', Finset.sum_const_zero, ENNReal.ofReal_zero]

end CSLibExtTest.Algorithms.Lean.Random.KnuthYaoTree
