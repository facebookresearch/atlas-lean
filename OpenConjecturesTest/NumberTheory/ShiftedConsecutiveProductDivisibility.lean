/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.ShiftedConsecutiveProductDivisibility.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.ShiftedConsecutiveProductDivisibility

-- Source examples: n=2,k=5 and n=3,k=4.
example : (∏ i ∈ Finset.range 5, (2 + i)) ∣
    (∏ i ∈ Finset.range 5, (2 + 5 + i)) := by decide
example : (∏ i ∈ Finset.range 4, (3 + i)) ∣
    (∏ i ∈ Finset.range 4, (3 + 4 + i)) := by decide
example : ¬ (∏ i ∈ Finset.range 1, (2 + i)) ∣
    (∏ i ∈ Finset.range 1, (2 + 1 + i)) := by decide
example (h : adjacent_equal_length_product_divisibility) :
    ∃ k : ℕ, 1 ≤ k ∧ (∏ i ∈ Finset.range k, (3 + i)) ∣
      (∏ i ∈ Finset.range k, (3 + k + i)) := h 3 (by decide)
