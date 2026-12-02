/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MultipleZeta.OOZDuality

open MetaMathlibExt PowerSeries

private abbrev AdmissibleWords : Set (List ℕ) :=
  {w | (∀ a ∈ w, 1 ≤ a) ∧ ∀ a ∈ w.head?, 2 ≤ a}

private noncomputable abbrev word (w : List ℕ) : List ℕ →₀ ℚ := Finsupp.single w 1

-- The head weights at 2 and 3 are both 1; the tail weights at 1 and 2 are both 1.
-- In particular the (2, 1) term must be added back when both proper drops are subtracted.
private lemma small_images :
    oozToBZ [3, 2] = word [2, 1] + word [2, 2] + word [3, 1] + word [3, 2] ∧
    oozToBZ [3, 1] = word [2, 1] + word [3, 1] ∧
    oozToBZ [2, 2] = word [2, 1] + word [2, 2] ∧
    oozToBZ [2, 1] = word [2, 1] := by
  have h23 : Finset.Icc 2 3 = {2, 3} := by decide
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext v <;>
    rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
    norm_num [oozToBZ_cons_apply, oozToBZTail_apply, h23, h12, Finsupp.single_apply, Nat.choose]
  all_goals
    by_cases ha2 : a = 2 <;> by_cases ha3 : a = 3 <;>
      by_cases hb1 : b = 1 <;> by_cases hb2 : b = 2 <;>
      norm_num [ha2, ha3, hb1, hb2, eq_comm] at *

private noncomputable def preimage : List ℕ →₀ ℚ :=
  word [3, 2] - word [3, 1] - word [2, 2] + word [2, 1]

private lemma image_preimage : Finsupp.linearCombination ℚ oozToBZ preimage = word [3, 2] := by
  simp only [preimage, map_add, map_sub, Finsupp.linearCombination_single, one_smul,
    small_images.1, small_images.2.1, small_images.2.2.1, small_images.2.2.2]
  abel

example : Finsupp.linearCombination ℚ oozToBZ (word []) = word [] := by
  simp [oozToBZ_nil]

example : Finsupp.linearCombination ℚ oozToBZ (word [3, 2]) ∈
    Finsupp.supported ℚ ℚ AdmissibleWords := by
  rw [Finsupp.linearCombination_single, one_smul, small_images.1]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Finsupp.single_mem_supported ℚ 1 (by decide)

example : ∃ x ∈ Finsupp.supported ℚ ℚ AdmissibleWords,
    Finsupp.linearCombination ℚ oozToBZ x = word [3, 2] := by
  refine ⟨preimage, ?_, image_preimage⟩
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_ <;>
    exact Finsupp.single_mem_supported ℚ 1 (by decide)

-- On the line through the signed preimage, the coefficient at (3, 2) recovers the input scalar.
example (a b : ℚ) :
    Finsupp.linearCombination ℚ oozToBZ (a • preimage) =
      Finsupp.linearCombination ℚ oozToBZ (b • preimage) ↔ a = b := by
  simp only [map_smul, image_preimage]
  constructor
  · intro h
    simpa [Finsupp.smul_apply] using congrArg (fun f : List ℕ →₀ ℚ => f [3, 2]) h
  · rintro rfl
    rfl

example : Set.BijOn (Finsupp.linearCombination ℚ oozToBZ)
    (Finsupp.supported ℚ ℚ AdmissibleWords) (Finsupp.supported ℚ ℚ AdmissibleWords) :=
  bijOn_linearCombination_oozToBZ

-- The coefficient at (3, 2) comes from binom(2, 1) * binom(2, 1).
example : oozToBZ [4, 3] [3, 2] = 4 := by
  norm_num [oozToBZ_cons_apply, oozToBZTail_apply, Finset.mem_Icc, Nat.choose]

-- The coefficient of q² uses the terms m = 1 and m = 2 in the truncated series.
private theorem degreeTwoRange : Finset.Ioo (0 : ℕ) 3 = {1, 2} := by decide

private noncomputable abbrev inverseFactor (m : ℕ) : ℚ⟦X⟧ := (1 - X ^ m)⁻¹

private theorem constant_inverseFactor (m : ℕ) (hm : m ≠ 0) :
    constantCoeff (inverseFactor m) = 1 := by
  simp [inverseFactor, constantCoeff_inv, hm]

private theorem coeff_one_inverseFactor : coeff 1 (inverseFactor 1) = 1 := by
  have hunit : (1 - X) * inverseFactor 1 = (1 : ℚ⟦X⟧) := by
    simpa only [inverseFactor, pow_one] using
      PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧)) (by simp)
  have hstep : inverseFactor 1 = 1 + X * inverseFactor 1 := by linear_combination hunit
  calc
    coeff 1 (inverseFactor 1) = coeff 1 (1 + X * inverseFactor 1) := congrArg _ hstep
    _ = 1 := by
      rw [map_add, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff, constant_inverseFactor 1 (by decide)]
      simp [coeff_one]

private theorem coeff_two_first (a : ℕ) :
    coeff 2 ((X : ℚ⟦X⟧) * ((1 - X)⁻¹) ^ a) = (a : ℚ) := by
  have h := coeff_X_pow_mul (inverseFactor 1 ^ a) 1 1
  rw [coeff_one_pow, coeff_one_inverseFactor, constant_inverseFactor 1 (by decide)] at h
  simpa only [inverseFactor, pow_one, mul_one, one_pow] using h

private theorem coeff_two_square (m a : ℕ) (hm : m ≠ 0) :
    coeff 2 ((X : ℚ⟦X⟧) ^ 2 * inverseFactor m ^ a) = 1 := by
  rw [coeff_X_pow_mul (inverseFactor m ^ a) 2 0, coeff_zero_eq_constantCoeff, map_pow,
    constant_inverseFactor m hm, one_pow]

private theorem image_three : oozToBZ [3] = word [2] + word [3] := by
  have h23 : Finset.Icc 2 3 = {2, 3} := by decide
  ext v
  rcases v with _ | ⟨a, _ | ⟨b, bs⟩⟩
  · norm_num [oozToBZ_cons_apply, word, Finsupp.single_apply]
  · by_cases ha2 : a = 2 <;> by_cases ha3 : a = 3 <;>
      norm_num [oozToBZ_cons_apply, oozToBZTail_apply, h23, word, Finsupp.single_apply,
        ha2, ha3, eq_comm, Nat.choose]
  · simp [oozToBZ_cons_apply, oozToBZTail_apply, word]

-- Compute q² on both sides without using the conversion theorem. The BZ terms contribute
-- 3 and 1, so dropping either term or changing either binomial weight fails the comparison.
example : coeff 2 (oozQMZV [3]) = coeff 2 ((oozToBZ [3]).sum fun w c => c • bzQMZV w) := by
  have hOOZ : coeff 2 (oozQMZV [3]) = 4 := by
    rw [coeff_oozQMZV_cons, degreeTwoRange, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [oozQMZVPartial_nil, mul_one, map_add, pow_one]
    rw [coeff_two_first, coeff_two_square 2 3 (by decide)]
    norm_num
  have hBZ₂ : coeff 2 (bzQMZV [2]) = 3 := by
    rw [coeff_bzQMZV_eq_coeff_partial [2] (by simp) (M := 3) (by decide)]
    simp only [List.map_cons, List.map_nil, qMZVPartial_cons, degreeTwoRange,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), qMZVPartial_nil, Polynomial.aeval_X,
      Nat.reduceSub, pow_one, mul_one, map_add]
    rw [coeff_two_first, coeff_two_square 2 2 (by decide)]
    norm_num
  have hBZ₃ : coeff 2 (bzQMZV [3]) = 1 := by
    rw [coeff_bzQMZV_eq_coeff_partial [3] (by simp) (M := 3) (by decide)]
    simp only [List.map_cons, List.map_nil, qMZVPartial_cons, degreeTwoRange,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), qMZVPartial_nil, map_pow, Polynomial.aeval_X,
      Nat.reduceSub, ← pow_mul, Nat.reduceMul, Nat.one_mul, mul_one, map_add]
    change coeff 2 (X ^ 2 * inverseFactor 1 ^ 3) + coeff 2 (X ^ 4 * inverseFactor 2 ^ 3) = 1
    rw [coeff_two_square 1 3 (by decide), coeff_X_pow_mul']
    norm_num
  rw [hOOZ, ← Finsupp.linearCombination_apply, image_three, map_add,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
    map_add, hBZ₂, hBZ₃]
  norm_num

-- Exercise the public change of basis at this index.
example : oozQMZV [2] = bzQMZV [2] := by
  simpa [oozToBZ_two] using oozQMZV_eq_sum_bzQMZV_oozToBZ [2] (by simp) (by simp)
