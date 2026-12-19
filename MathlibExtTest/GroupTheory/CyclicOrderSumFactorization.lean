/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicOrderSumFactorization

/-!
# Tests for the prime-factorization formula for a cyclic order sum

The formula applies to every finite cyclic group; for the trivial group it gives `1`.
-/

namespace MathlibExtTest.GroupTheory.CyclicOrderSumFactorization

open MetaMathlibExt Group

example (G : Type*) [Group G] [Fintype G] [IsCyclic G] :
    (sumOfElementOrders G : ℚ) = ∏ p ∈ (Fintype.card G).primeFactors,
      (((p : ℚ) ^ (2 * (Fintype.card G).factorization p + 1) + 1) / (p + 1)) :=
  sumOfElementOrders_eq_prod_primeFactors

example (G : Type*) [Group G] [Fintype G] [IsCyclic G] (h : Fintype.card G = 1) :
    (sumOfElementOrders G : ℚ) = 1 := by
  rw [sumOfElementOrders_eq_prod_primeFactors, h]
  simp

end MathlibExtTest.GroupTheory.CyclicOrderSumFactorization
