/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicBracketsForSmoothIntegerCounts

example : (Nat.smoothNumbersUpTo 1000 (11 + 1)).card = 192 := by decide +kernel

example : ∃ k : ℕ, 2 ^ Nat.log 2 1000 * 2001 ^ (2 ^ k) < 2002 ^ (2 ^ k) :=
  (MetaMathlibExt.dyadic_brackets_for_smooth_integer_counts 1000 11 (by decide) (by decide)).2.2
