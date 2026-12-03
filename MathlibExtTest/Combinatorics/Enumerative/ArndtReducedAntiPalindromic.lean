/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Enumerative.ArndtReducedAntiPalindromic

open MetaMathlibExt

-- The middle part of any odd-length tuple is read last.
example (k : ℕ) : (outerIndexEquiv (2 * k + 1) (Fin.last (2 * k)) : ℕ) = k := by
  change (if (2 * k) % 2 = 0 then (2 * k) / 2 else 2 * k + 1 - 1 - (2 * k) / 2) = k
  split <;> omega

-- Theorem 7, p. 10: read the pairs (2, 1) and (3, 2), then the middle part 6.
example :
    (fun i ↦ (![2, 3, 6, 2, 1] : Fin 5 → ℕ) (outerIndexEquiv 5 i)) = ![2, 1, 3, 2, 6] := by
  decide

example :
    (fun i ↦ (![2, 1, 3, 2, 6] : Fin 5 → ℕ) ((outerIndexEquiv 5).symm i)) = ![2, 3, 6, 2, 1] := by
  decide

-- An even-length example uses every part in a pair, with no part left over.
example : (fun i ↦ (![4, 3, 2, 1] : Fin 4 → ℕ) (outerIndexEquiv 4 i)) = ![4, 1, 3, 2] := by
  decide

example : (fun i ↦ (![4, 1, 3, 2] : Fin 4 → ℕ) ((outerIndexEquiv 4).symm i)) = ![4, 3, 2, 1] := by
  decide

-- The empty tuple counts only at weight zero; a single part must be positive.
example : reducedAntiPalindromicCompositionCount 0 0 = 1 ∧
    reducedAntiPalindromicCompositionCount 1 0 = 0 ∧
    reducedAntiPalindromicCompositionCount 0 1 = 0 ∧
    reducedAntiPalindromicCompositionCount 0 2 = 0 ∧
    reducedAntiPalindromicCompositionCount 1 1 = 1 := by
  decide

-- Table 1, p. 5, includes both parities of the length.
example : reducedAntiPalindromicCompositionCount 6 3 = 4 ∧
    reducedAntiPalindromicCompositionCount 6 4 = 1 ∧
    reducedAntiPalindromicCompositionCount 7 5 = 1 := by
  decide

example (n m : ℕ) :
    reducedAntiPalindromicCompositionCount n m = arndtCompositionCount (fun _ => True) n m :=
  reducedAntiPalindromicCompositionCount_eq_arndtCompositionCount n m
