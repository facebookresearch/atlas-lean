/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SingletonBucketJointCounts
import Mathlib.Tactic

/-! # Joint singleton counts in random hash tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64; §3.5.5, Definition 3.31, p. 72. Vadhan specifies joint uniformity on distinct queried keys. The occupancy count for isolation from all other keys and its factorial moments are derived here. -/

open MathlibExt.Probability.SingletonBucketJointCounts Finset
namespace SingletonBucketJointCountsTest
-- Three uniform keys in two buckets: a marked singleton occurs on exactly two of the eight
-- maps, but two different keys are never simultaneously singletons.
example : #{h : Fin 3 → Bool | ∀ j, h j=h 0 → j=0} = 2 ∧
    #{h : Fin 3 → Bool | (∀ j, h j=h 0 → j=0) ∧ (∀ j, h j=h 1 → j=1)} = 0 := by decide +kernel
-- Slopes and intercepts modulo three give pairwise-independent outputs at distinct keys,
-- yet all three keys are isolated for six of nine seeds, rather than six of 27 maps.
private def affine (s : ZMod 3 × ZMod 3) (i : ZMod 3) := s.1*i+s.2
example : (∀ i j : ZMod 3, i ≠ j → ∀ a b : ZMod 3,
    #{s : ZMod 3 × ZMod 3 | affine s i=a ∧ affine s j=b} = 1) ∧
    #{s : ZMod 3 × ZMod 3 | ∀ i j, affine s i=affine s j → i=j} = 6 := by decide +kernel
-- The public API on the same example: one marked key, and both factorial-moment totals.
open Classical in
example : #{h : Fin 3 → Bool | Alone h 0} = 2 := by
  simpa [Nat.descFactorial] using joint (I := Fin 3) (B := Bool) {0}
open Classical in
example : ∑ h : Fin 3 → Bool, #{i | Alone h i} = 6 := by
  simpa [Nat.descFactorial] using (moments (I := Fin 3) (B := Bool)).1
open Classical in
example : ∑ h : Fin 3 → Bool, #{i | Alone h i} * (#{i | Alone h i} - 1) = 0 := by
  simpa [Nat.descFactorial] using (moments (I := Fin 3) (B := Bool)).2
end SingletonBucketJointCountsTest
