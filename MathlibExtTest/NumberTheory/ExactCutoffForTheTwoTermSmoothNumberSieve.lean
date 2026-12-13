/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExactCutoffForTheTwoTermSmoothNumberSieve

import Mathlib

example :
    let P (n : ℕ) := n.primesLE.filter (7 < ·)
    let approx (n : ℕ) : ℤ := (n : ℤ) - (∑ p ∈ P n, n / p : ℕ) +
      (∑ t ∈ (P n).powersetCard 2, n / t.prod id : ℕ)
    approx 2430 = (Nat.smoothNumbersUpTo 2430 8).card ∧
      approx 2431 ≠ (Nat.smoothNumbersUpTo 2431 8).card := by
  intro P approx
  have h := MetaMathlibExt.exact_cutoff_for_the_two_term_smooth_number_sieve.2.2.1
  exact ⟨(h 2430).2 (by decide), (h 2431).not.mpr (by decide)⟩
