/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumPalindrome
import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumPalindromeSmall
import MathlibExt.Combinatorics.Words.FibonacciFactorization

namespace MetaMathlibExt

-- At the first admissible index, reversing the gap word gives the singleton 3.
example : (upperWythoffUnsumPalindrome 1).reverse = [3] :=
  (upperWythoffUnsumPalindrome_reverse (i := 1) le_rfl).trans upperWythoffUnsumPalindrome_one

-- Reflection identifies individual gaps, including the two outermost positions.
example {i k : ℕ} (hi : 1 ≤ i) (hk : k < (upperWythoffUnsumPalindrome i).length) :
    (upperWythoffUnsumPalindrome i)[k] =
      (upperWythoffUnsumPalindrome i)[(upperWythoffUnsumPalindrome i).length - 1 - k]'(
        Nat.sub_one_sub_lt_of_lt hk) := by
  simpa only [upperWythoffUnsumPalindrome_reverse hi] using List.getElem_eq_getElem_reverse hk

-- These concrete comparisons use the independently computed gap words, not the prefix criterion.
example : upperWythoffUnsumPalindrome 1 <+: upperWythoffUnsumPalindrome 2 := by
  rw [upperWythoffUnsumPalindrome_one, upperWythoffUnsumPalindrome_two_three.1]
  decide

example : ¬ (upperWythoffUnsumPalindrome 2 <+: upperWythoffUnsumPalindrome 3) := by
  rw [upperWythoffUnsumPalindrome_two_three.1, upperWythoffUnsumPalindrome_two_three.2]
  decide

-- The public criterion decides prefixhood from parity without computing any digits.
example : upperWythoffUnsumPalindrome 5 <+: upperWythoffUnsumPalindrome 6 :=
  (upperWythoffUnsumPalindrome_isPrefix_succ_iff (i := 5) (by decide)).2 (by decide)

-- Compute from the finite word, without using the palindrome recursion.
private theorem palindrome_four : upperWythoffUnsumPalindrome 4 = [3, 5, 3, 5, 3] := by
  rw [upperWythoffUnsumPalindrome_eq_fibWord 2, fibWord_add_two 1, fibWord_add_two 0,
    fibWord_zero, ← fibWord_factorization 0]
  decide

private theorem palindrome_five : upperWythoffUnsumPalindrome 5 = [3, 5, 3, 5, 5, 3, 5, 3] := by
  rw [upperWythoffUnsumPalindrome_eq_fibWord 3, fibWord_add_two 2, fibWord_add_two 1,
    fibWord_add_two 0, fibWord_zero, ← fibWord_factorization 0]
  decide

-- The initial lengths, the length recursion, and its Fibonacci values.
example : (upperWythoffUnsumPalindrome 1).length = 1 ∧
    (upperWythoffUnsumPalindrome 2).length = 2 ∧
    (upperWythoffUnsumPalindrome 5).length =
      (upperWythoffUnsumPalindrome 4).length + (upperWythoffUnsumPalindrome 3).length ∧
    (upperWythoffUnsumPalindrome 5).length = Nat.fib 6 := by
  rw [upperWythoffUnsumPalindrome_one, upperWythoffUnsumPalindrome_two_three.1,
    upperWythoffUnsumPalindrome_two_three.2, palindrome_four, palindrome_five]
  decide

-- The first even step uses the singleton W₁; at i = 4 both inputs have an interior.
example : upperWythoffUnsumPalindrome 3 =
    3 :: (upperWythoffUnsumPalindrome 2).tail.dropLast ++ 5 :: upperWythoffUnsumPalindrome 1 := by
  rw [upperWythoffUnsumPalindrome_one, upperWythoffUnsumPalindrome_two_three.1,
    upperWythoffUnsumPalindrome_two_three.2]
  decide

example : upperWythoffUnsumPalindrome 5 =
    3 :: (upperWythoffUnsumPalindrome 4).tail.dropLast ++ 5 :: upperWythoffUnsumPalindrome 3 := by
  rw [palindrome_four, palindrome_five, upperWythoffUnsumPalindrome_two_three.2]
  decide

example : upperWythoffUnsumPalindrome 4 = upperWythoffUnsumPalindrome 3 ++
    5 :: (upperWythoffUnsumPalindrome 2).tail.dropLast ++ [3] := by
  rw [palindrome_four, upperWythoffUnsumPalindrome_two_three.1,
    upperWythoffUnsumPalindrome_two_three.2]
  decide

-- An API client can obtain a length recurrence without computing the words.
example : (upperWythoffUnsumPalindrome 7).length =
    (upperWythoffUnsumPalindrome 6).length + (upperWythoffUnsumPalindrome 5).length :=
  (upperWythoffUnsumPalindrome_succ.1 6 (by decide)).2.2

end MetaMathlibExt
