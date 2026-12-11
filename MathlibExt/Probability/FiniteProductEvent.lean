/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weights of events in all coordinates of a finite product

When the one-coordinate weights are probabilities, the identity below computes the probability
that every one of a block of independent draws belongs to the same event.
-/

@[expose] public section

namespace Fintype

/-- For a finite outcome type, weights in a commutative semiring, a decidable event `E`, and
any natural block length `k`, the sum of product weights of words lying coordinatewise in `E`
is the `k`th power of the weight of `E`. No positivity or normalization is required; for `k = 0`
both sides are one.

Sources: finite distributivity (`Fintype.sum_pow`); the probability interpretation is used in
Galla, Wicke and Fischer, arXiv:1706.05568v3, §1.1.1, equation (2). -/
theorem sum_prod_ite_forall {α R : Type*} [Fintype α] [CommSemiring R] (w : α → R)
    (E : α → Prop) [DecidablePred E] (k : ℕ) :
    (∑ x : Fin k → α, if ∀ i, E (x i) then ∏ i, w (x i) else 0) =
      (∑ a, if E a then w a else 0) ^ k := by
  classical
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∀ i, E (x i)
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]

end Fintype
