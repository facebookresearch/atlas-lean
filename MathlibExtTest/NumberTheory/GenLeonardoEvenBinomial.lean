/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GenLeonardoEvenBinomial

/-! # A negative parameter in both generalized Leonardo binomial sums -/

open MetaMathlibExt

example : (∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℤ) * genLeonardo (-2) (2 * i)) = -2 := by
  have h := (genLeonardo_binomial_sum_two_mul (-2) 1 0).1
  simpa [genLeonardo] using h

example : (∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℤ) * genLeonardoCompanion (-2) (2 * i)) =
    -4 := by
  simpa [genLeonardoCompanion, genLeonardo] using
    (genLeonardo_binomial_sum_two_mul (-2) 1 0).2
