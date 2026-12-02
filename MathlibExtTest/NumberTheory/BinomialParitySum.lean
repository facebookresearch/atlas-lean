/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialParitySum

open MetaMathlibExt

private theorem binary_runs_seven : binaryRunLengths 7 = [3] := by
  rw [binary_run_lengths_eq, show Nat.digits 2 7 = [1, 1, 1] by decide]
  simp [bit_run_lengths_cons, bit_run_lengths_nil]

private theorem binary_runs_fifty_five : binaryRunLengths 55 = [3, 2] := by
  rw [binary_run_lengths_eq, show Nat.digits 2 55 = [1, 1, 1, 0, 1, 1] by decide]
  simp [bit_run_lengths_cons, bit_run_lengths_nil]

-- The single term at k = 0 contributes 1 for every m, including m = 0.
example (m : ℕ) :
    ∑ k ∈ Finset.range 1, ((2 ^ m * k).choose k * (0 : ℕ).choose k) % 2 = 1 := by
  simpa only [pow_zero, Nat.sub_self, Nat.zero_add, ite_eq_left (dvd_zero m)] using
    sum_choose_two_pow_mul_mod_two_two_pow_sub_one m 0

-- A positive exponent is outside the multiples of zero.
example : ∑ k ∈ Finset.range 8, (k.choose (7 + k) * (7 : ℕ).choose k) % 2 = 0 := by
  have h : ¬ 0 ∣ (3 : ℕ) := by decide
  simpa only [pow_zero, one_mul, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, ite_eq_right h] using
    sum_choose_two_pow_mul_mod_two_two_pow_sub_one 0 3

-- A shift by one bit contributes 1 for every exponent.
example (ℓ : ℕ) :
    ∑ k ∈ Finset.range (2 ^ ℓ - 1 + 1),
      ((2 * k).choose (2 ^ ℓ - 1 + k) * (2 ^ ℓ - 1).choose k) % 2 = 1 := by
  simpa only [pow_one, ite_eq_left (one_dvd ℓ)] using
    sum_choose_two_pow_mul_mod_two_two_pow_sub_one 1 ℓ

example : ∑ k ∈ Finset.range 8, ((4 * k).choose (7 + k) * (7 : ℕ).choose k) % 2 = 0 := by
  have h : ¬ 2 ∣ (3 : ℕ) := by decide
  simpa only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, ite_eq_right h] using
    sum_choose_two_pow_mul_mod_two_two_pow_sub_one 2 3

example : ∑ k ∈ Finset.range 16, ((4 * k).choose (15 + k) * (15 : ℕ).choose k) % 2 = 1 := by
  have h : 2 ∣ (4 : ℕ) := by decide
  simpa only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, ite_eq_left h] using
    sum_choose_two_pow_mul_mod_two_two_pow_sub_one 2 4

-- Zero has no runs, and a single 1-bit creates no adjacent pair.
example : ((∑ k ∈ Finset.range (0 + 1),
    (Nat.choose 0 (2 * k) * Nat.choose 0 k) % 2 : ℕ) : ℤ) = 1 := by
  rw [runLengthTransform_choose_two_mul_pow_two, runLengthTransform_zero]

example : ((∑ k ∈ Finset.range (8 + 1),
    (Nat.choose 8 (2 * k) * Nat.choose 8 k) % 2 : ℕ) : ℤ) = 1 := by
  rw [runLengthTransform_choose_two_mul_pow_two, run_length_transform_eq, binary_run_lengths_eq,
    show Nat.digits 2 8 = [0, 0, 0, 1] by decide]
  simp [bit_run_lengths_cons, bit_run_lengths_nil]

-- The runs of 110111₂ have different lengths and contribute factors 2 and 4.
example : ((∑ k ∈ Finset.range (55 + 1),
    (Nat.choose 55 (2 * k) * Nat.choose 55 k) % 2 : ℕ) : ℤ) = 8 := by
  rw [runLengthTransform_choose_two_mul_pow_two, run_length_transform_eq, binary_runs_fifty_five]
  decide

-- Zero has only the empty submask.
example : ((∑ k ∈ Finset.range (0 + 1),
    ((0 + 2 * k).choose (2 * k) * (0 : ℕ).choose k) % 2 : ℕ) : ℤ) = 1 := by
  rw [runLengthTransform_choose_add_two_mul_one_two, runLengthTransform_zero]

-- A single run of three ones contributes two choices, not three or four.
example : ((∑ k ∈ Finset.range (7 + 1),
    ((7 + 2 * k).choose (2 * k) * (7 : ℕ).choose k) % 2 : ℕ) : ℤ) = 2 := by
  rw [runLengthTransform_choose_add_two_mul_one_two, run_length_transform_eq, binary_runs_seven]
  decide

-- The unequal runs of 10110₂ both contribute, even with a trailing zero.
example : ((∑ k ∈ Finset.range (22 + 1),
    ((22 + 2 * k).choose (2 * k) * (22 : ℕ).choose k) % 2 : ℕ) : ℤ) = 4 := by
  rw [runLengthTransform_choose_add_two_mul_one_two, run_length_transform_eq, binary_run_lengths_eq,
    show Nat.digits 2 22 = [0, 1, 1, 0, 1] by decide]
  simp [bit_run_lengths_cons, bit_run_lengths_nil]

-- Check the orientation of the selected bits directly: the survivors for 10110₂ are
-- the submasks of 10100₂, not of 10010₂.
example : ((Finset.range 23).filter
    (fun k => ((22 + 2 * k).choose (2 * k) * (22 : ℕ).choose k) % 2 = 1)) = {0, 4, 16, 20} := by
  decide

-- 110110₂ has two runs of length 2 and ends in a zero.
example : ∑ k ∈ Finset.range (54 + 1), ((2 ^ (2 : ℕ) * k).choose (54 + k) *
    (54 : ℕ).choose k) % 2 = 1 := by
  rw [sum_choose_two_pow_mul_mod_two_eq, binary_run_lengths_eq,
    show Nat.digits 2 54 = [0, 1, 1, 0, 1, 1] by decide]
  simp [bit_run_lengths_cons, bit_run_lengths_nil]

-- 110111₂ has an odd-length run, so it has no contributing term when m = 2.
example : ∑ k ∈ Finset.range (55 + 1), ((2 ^ (2 : ℕ) * k).choose (55 + k) *
    (55 : ℕ).choose k) % 2 = 0 := by
  rw [sum_choose_two_pow_mul_mod_two_eq, binary_runs_fifty_five]
  decide +kernel

-- For m = 0 the nonempty run in 100₂ cannot have length divisible by zero.
example : ∑ k ∈ Finset.range (4 + 1), ((2 ^ (0 : ℕ) * k).choose (4 + k) *
    (4 : ℕ).choose k) % 2 = 0 := by
  rw [sum_choose_two_pow_mul_mod_two_eq, binary_run_lengths_eq,
    show Nat.digits 2 4 = [0, 0, 1] by decide]
  simp [bit_run_lengths_cons, bit_run_lengths_nil]

-- Compute the contributing index directly, independently of the run-length criterion.
example : ((Finset.range 55).filter
    (fun k => ((4 * k).choose (54 + k) * (54 : ℕ).choose k) % 2 = 1)) = {18} := by
  decide +kernel

-- A singleton run leaves no selectable bit: only `k = 0` contributes.
example : (∑ k ∈ Finset.range 2, ((1 - k).choose (2 * k) * (1 : ℕ).choose k) % 2) = 1 ∧
    runLengthTransform (fun i => (Nat.fib (i + 1) : ℤ)) 1 = 1 := by
  refine ⟨by decide, ?_⟩
  rw [run_length_transform_eq, binary_run_lengths_eq, show Nat.digits 2 1 = [1] by decide]
  simp [bit_run_lengths_cons, bit_run_lengths_nil]

-- A run of two leaves one selectable bit: `k = 0, 1`.
example : (∑ k ∈ Finset.range 4, ((3 - k).choose (2 * k) * (3 : ℕ).choose k) % 2) = 2 ∧
    runLengthTransform (fun i => (Nat.fib (i + 1) : ℤ)) 3 = 2 := by
  refine ⟨by decide, ?_⟩
  rw [run_length_transform_eq, binary_run_lengths_eq, show Nat.digits 2 3 = [1, 1] by decide]
  simp [bit_run_lengths_cons, bit_run_lengths_nil]
  decide

-- The two selectable bits in a run of three cannot both be selected.
example : (∑ k ∈ Finset.range 8, ((7 - k).choose (2 * k) * (7 : ℕ).choose k) % 2) = 3 ∧
    runLengthTransform (fun i => (Nat.fib (i + 1) : ℤ)) 7 = 3 := by
  refine ⟨by decide, ?_⟩
  rw [run_length_transform_eq, binary_runs_seven]
  decide

private theorem fib_transform_fifty_five :
    runLengthTransform (fun i => (Nat.fib (i + 1) : ℤ)) 55 = 6 := by
  rw [run_length_transform_eq, binary_runs_fifty_five]
  decide

-- The separate runs of 110111₂ give three and two choices, respectively. Compute the
-- parity sum directly as well as the run product, without using the general theorem.
example : (∑ k ∈ Finset.range 56, ((55 - k).choose (2 * k) * (55 : ℕ).choose k) % 2) = 6 ∧
    runLengthTransform (fun i => (Nat.fib (i + 1) : ℤ)) 55 = 6 :=
  ⟨by decide +kernel, fib_transform_fifty_five⟩

example : ((∑ k ∈ Finset.range (55 + 1),
    ((55 - k).choose (2 * k) * (55 : ℕ).choose k) % 2 : ℕ) : ℤ) = 6 := by
  rw [runLengthTransform_choose_sub_two_mul_fib, fib_transform_fifty_five]
