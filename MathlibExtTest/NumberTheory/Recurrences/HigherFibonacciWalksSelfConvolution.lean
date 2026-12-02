/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksSelfConvolution
import Mathlib.Tactic.NormNum

/-! # Tests for higher-order Fibonacci self-convolution -/

namespace MathlibExtTest.NumberTheory.Recurrences.HigherFibonacciWalksSelfConvolution

open MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksWanted

-- At the first admissible index for order two, the only nonzero product is F₁ · F₁.
example (F : ℤ → ℚ) (hF : IsStandardHigherFib 2 F) (h₀ : F 0 = 0) (h₁ : F 1 = 1) :
    higherFibWalk F 2 0 = 1 := by
  calc
    _ = ∑ i ∈ Finset.range 3, F (i : ℤ) * F (2 - (i : ℤ)) :=
      (higherFib_selfConvolution_eq_weighted_sums 2 (by decide) F hF 2 (by decide)).1.symm
    _ = 1 := by norm_num [Finset.sum_range_succ, h₀, h₁]

-- At order one the shift vanishes; there are four products, each equal to one.
private theorem walk_one_three (hF : IsStandardHigherFib 1 (fun _ => 1)) :
    higherFibWalk (fun _ => 1) 1 3 = 4 := by
  calc
    _ = ∑ _i ∈ Finset.range 4, (1 : ℚ) * 1 :=
      (higherFib_selfConvolution_eq_weighted_sums 1 le_rfl _ hF 3 (by decide)).1.symm
    _ = 4 := by simp

-- At order two and length three, both sides of the formula can be computed without it.
example (hF : IsStandardHigherFib 2 (fun i => (Int.fib i : ℚ))) :
    let F : ℤ → ℚ := fun i => (Int.fib i : ℚ)
    let N : ℤ := ((3 : ℕ) : ℤ) - 1
    let q : ℚ := 3 / 4
    higherFibWalk F 2 3 = 10 ∧
      (4 / 3 : ℚ) ^ (3 : ℕ) + (16 / 27) *
        (4 * weightedHigherFibSum F 2 N 2 q + weightedHigherFibMomentSum F 2 N 2 q -
          2 * weightedHigherFibSum F 2 N 1 q - weightedHigherFibMomentSum F 2 N 1 q) = 10 := by
  dsimp only
  constructor
  · -- At unshifted index five, the six products are 0, 3, 2, 2, 3, 0.
    calc
      _ = ∑ i ∈ Finset.range 6, (Int.fib (i : ℤ) : ℚ) * (Int.fib (5 - (i : ℤ)) : ℚ) :=
        (higherFib_selfConvolution_eq_weighted_sums 2 (by decide) _ hF 5 (by decide)).1.symm
      _ = 10 := by decide +kernel
  · -- The four sums in the bracket are 67/16, 39/8, 23/8, and 3, respectively.
    simp only [weightedHigherFibSum_range, weightedHigherFibMomentSum_range]
    decide +kernel

-- A client evaluates the shifted count by the weighted formula at a nonzero index.
example (hF : IsStandardHigherFib 1 (fun _ => 1)) :
    (4 : ℚ) = 1 + (1 / 2) * (3 * weightedHigherFibSum (fun _ => 1) 1 2 1 1 +
      weightedHigherFibMomentSum (fun _ => 1) 1 2 1 1 -
      weightedHigherFibSum (fun _ => 1) 1 2 0 1 -
      weightedHigherFibMomentSum (fun _ => 1) 1 2 0 1) := by
  rw [← walk_one_three hF]
  have hw := higherFibWalk_eq_weighted_sums 1 le_rfl (fun _ => 1) hF 3
  norm_num at hw ⊢
  exact hw

end MathlibExtTest.NumberTheory.Recurrences.HigherFibonacciWalksSelfConvolution
