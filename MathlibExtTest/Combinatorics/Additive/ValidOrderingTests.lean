/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ValidOrdering

/-! Tests for orderings with distinct nonempty partial sums in prime residue fields. -/

-- A client obtains an ordering using the large-prime threshold supplied by the theorem.
example (c : ℝ) (hc : 0 < c) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) (A : Finset (ZMod p)), p₀ ≤ p → p.Prime → 0 ∉ A →
      (A.card : ℝ) ≤ Real.exp (c * (Real.log (p : ℝ)) ^ ((1 : ℝ) / 4)) →
      ∃ a : List (ZMod p), a.Nodup ∧ a.toFinset = A ∧ (a.scanl (· + ·) (0 : ZMod p)).tail.Nodup := by
  obtain ⟨p₀, h⟩ := ZMod.exists_valid_ordering c hc
  exact ⟨p₀, fun p A hp hprime hA hcard => h p hp hprime A hA hcard⟩

-- The hypotheses can be met above the theorem's threshold with a nonempty set.
example : ∃ (p : ℕ) (a : List (ZMod p)), p.Prime ∧ a.Nodup ∧ a.toFinset = {1} ∧
    (a.scanl (· + ·) (0 : ZMod p)).tail.Nodup := by
  obtain ⟨p₀, h⟩ := ZMod.exists_valid_ordering 1 zero_lt_one
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes p₀
  have : Fact p.Prime := ⟨hprime⟩
  let A : Finset (ZMod p) := {1}
  have hzero : 0 ∉ A := by simp [A]
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  have hcard : (A.card : ℝ) ≤ Real.exp (1 * (Real.log (p : ℝ)) ^ ((1 : ℝ) / 4)) := by
    simpa [A] using Real.one_le_exp_iff.mpr (Real.rpow_nonneg hlog ((1 : ℝ) / 4))
  obtain ⟨a, ha, hset, hsum⟩ := h p hp hprime A hzero hcard
  exact ⟨p, a, hprime, ha, hset, hsum⟩

example :
    ([] : List (ZMod 5)).Nodup ∧ ([] : List (ZMod 5)).toFinset = ∅ ∧
      (([] : List (ZMod 5)).scanl (· + ·) (0 : ZMod 5)).tail.Nodup := by
  simp only [List.scanl_nil, List.tail_cons]
  decide

example :
    ([2] : List (ZMod 5)).Nodup ∧ ([2] : List (ZMod 5)).toFinset = {2} ∧
      (([2] : List (ZMod 5)).scanl (· + ·) (0 : ZMod 5)).tail.Nodup := by
  simp only [List.scanl_nil, List.scanl_cons, List.tail_cons]
  decide

-- The total sum is zero and the two nonempty partial sums are distinct.
example :
    ([1, -1] : List (ZMod 5)).Nodup ∧ ([1, -1] : List (ZMod 5)).toFinset = {1, -1} ∧
      (([1, -1] : List (ZMod 5)).scanl (· + ·) (0 : ZMod 5)).tail.Nodup ∧
      ([1, -1] : List (ZMod 5)).sum = 0 := by
  simp only [List.scanl_cons, List.scanl_nil, List.tail_cons, zero_add, add_neg_cancel]
  decide

-- Keeping the empty prefix would count zero twice for the same ordering.
example : ¬ (([1, -1] : List (ZMod 5)).scanl (· + ·) (0 : ZMod 5)).Nodup := by
  simp only [List.scanl_cons, List.scanl_nil, zero_add, add_neg_cancel]
  decide

-- If zero is allowed, every ordering of this zero-sum three-element set fails.
example : ¬ ∃ a : List (ZMod 5), a.Nodup ∧ a.toFinset = {0, 1, -1} ∧
    (a.scanl (· + ·) (0 : ZMod 5)).tail.Nodup := by
  rintro ⟨a, ha, hset, hvalid⟩
  have hperm : a.Perm ([0, 1, -1] : List (ZMod 5)) := by
    refine (List.perm_ext_iff_of_nodup ha (by decide)).2 ?_
    intro x
    rw [← List.mem_toFinset, hset]
    simp
  have hperms : ([0, 1, -1] : List (ZMod 5)).permutations' =
      [[0, 1, -1], [1, 0, -1], [1, -1, 0], [0, -1, 1], [-1, 0, 1], [-1, 1, 0]] := by decide
  have hall : (([0, 1, -1] : List (ZMod 5)).permutations'.all fun l =>
      decide (¬ (l.scanl (· + ·) (0 : ZMod 5)).tail.Nodup)) = true := by
    rw [hperms]
    simp only [List.all_cons, List.all_nil, List.scanl_cons, List.scanl_nil, List.tail_cons,
      zero_add, add_zero, add_neg_cancel, neg_add_cancel]
    decide
  exact (of_decide_eq_true (List.all_eq_true.mp hall a (List.mem_permutations'.mpr hperm))) hvalid
