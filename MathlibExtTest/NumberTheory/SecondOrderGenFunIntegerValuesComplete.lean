/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SecondOrderGenFunIntegerValuesComplete

set_option autoImplicit false

namespace MathlibExtTest.NumberTheory.SecondOrderGenFunIntegerValuesComplete

open MetaMathlibExt

-- Positive checks for `p = 1` (Fibonacci generating function).

example : ∃ z : ℤ, secondOrderGenValue 0 1 1 ((1 : ℚ) / 2) = z := by
  have h := (secondOrderGenValue_zero_one_integer_set 1 (by decide)).symm
  rw [Set.ext_iff] at h
  have hmem : ((1 : ℚ) / 2) ∈ {x : ℚ | ∃ n : ℤ, n ≠ -1 ∧
      x = (secondOrderBiSeq 1 0 1 n : ℚ) / secondOrderBiSeq 1 0 1 (n + 1)} :=
    ⟨2, by decide, by norm_num [secondOrderBiSeq, secondOrderFwd]⟩
  exact (h _).mp hmem

example : ∃ n : ℕ, secondOrderGenValue 0 1 1
    ((lucasU ⟨1, -1, by norm_num⟩ n : ℚ) / lucasU ⟨1, -1, by norm_num⟩ (n + 1)) = 2 :=
  (secondOrderGenValue_lucasU 1 (by decide)).2 ((1 : ℚ) / 2) 2 (by
    norm_num [secondOrderGenValue])

example :
    (∃ n : ℤ, secondOrderBiSeq 1 0 1 (n + 1) ≠ 0 ∧
      (0 : ℚ) = (secondOrderBiSeq 1 0 1 n : ℚ) / secondOrderBiSeq 1 0 1 (n + 1)) ∨
    ∃ n : ℤ, secondOrderBiSeq 1 (-1) 1 (n + 1) ≠ 0 ∧
      (0 : ℚ) = (secondOrderBiSeq 1 (-1) 1 n : ℚ) / secondOrderBiSeq 1 (-1) 1 (n + 1) :=
  secondOrderGenValue_one_one_families 1 (by decide) 0 ⟨1, by norm_num [secondOrderGenValue]⟩

-- Negative check: `p ≠ 0` is necessary in `secondOrderGenValue_zero_one_integer_set`:
-- at `p = 0`, `1` is not of the form `A^{(0,1)}_n / A^{(0,1)}_{n+1}` because every adjacent pair
-- of `secondOrderBiSeq 0 0 1` contains a `0`, yet `secondOrderGenValue 0 1 0 1 = 0 ∈ ℤ`.
example : ¬ (1 : ℚ) ∈ {x : ℚ | ∃ n : ℤ, n ≠ -1 ∧
    x = (secondOrderBiSeq 0 0 1 n : ℚ) / secondOrderBiSeq 0 0 1 (n + 1)} := by
  rintro ⟨n, -, h⟩
  have hrec : ∀ m : ℤ, secondOrderBiSeq 0 0 1 (m + 2) = secondOrderBiSeq 0 0 1 m := by
    intro m; simpa using secondOrderBiSeq_add_two 0 0 1 m
  have hnat : ∀ k : ℕ,
      secondOrderBiSeq 0 0 1 k = 0 ∨ secondOrderBiSeq 0 0 1 ((k : ℤ) + 1) = 0 := by
    intro k
    induction k with
    | zero => left; rfl
    | succ k ih =>
      have hc1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      have hc2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by omega
      rw [hc1, hc2, hrec]
      exact ih.symm
  have hneg : ∀ k : ℕ,
      secondOrderBiSeq 0 0 1 (-(k : ℤ)) = 0 ∨ secondOrderBiSeq 0 0 1 (-(k : ℤ) + 1) = 0 := by
    intro k
    induction k with
    | zero => left; rfl
    | succ k ih =>
      have e1 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
      have e2 : -((k + 1 : ℕ) : ℤ) + 2 = -(k : ℤ) + 1 := by omega
      have hr := hrec (-((k + 1 : ℕ) : ℤ))
      rw [e2] at hr
      rw [e1, ← hr]
      exact ih.symm
  have hper : secondOrderBiSeq 0 0 1 n = 0 ∨ secondOrderBiSeq 0 0 1 (n + 1) = 0 := by
    rcases n with k | k
    · exact hnat k
    · have hEq : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
      rw [hEq]
      exact hneg (k + 1)
  rcases hper with h0 | h1
  · rw [h0] at h; norm_num at h
  · rw [h1] at h; norm_num at h

end MathlibExtTest.NumberTheory.SecondOrderGenFunIntegerValuesComplete
