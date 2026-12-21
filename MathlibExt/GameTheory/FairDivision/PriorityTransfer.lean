/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Exchanging adjacent claimants in an arrival order -/

@[expose] public section
namespace MathlibExt.GameTheory.PriorityTransfer

/-- **One creditor's priority award.** At a position with claim $a$, total earlier claims
$P$ and estate $E$, pay the smaller of the claim and the positive part of $E-P$. This formula
also applies when earlier creditors exhaust the estate. Write all amounts in the same currency.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 11 Notes, p. 203, describes the sequential
payout in the random-arrival rule. This prefix-sum formula represents its individual awards. -/
noncomputable def award (E P a : ℝ) := min a (max 0 (E - P))

/-- **Transfer under an adjacent priority swap.** For nonnegative consecutive claims $a,b$
after a common prefix of total $P$, changing their order transfers the same amount from the
earlier creditor to the later one. With residual $r=E-P$, this amount is
$\max(0,\min(a,b,r,a+b-r))$. Every subsequent creditor has an unchanged award, whatever
claims occur between this pair and that creditor. Thus the loss from priority is positive
exactly when both claims are positive and the residual is strictly between zero and their sum.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 11 Notes, p. 203, describes the arrival
procedure. The local swap amount and its strictness criterion are derived here. -/
theorem swap_transfer (E P a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let r := E - P; let T := max 0 (min a (min b (min r (a + b - r))))
    award E P a - award E (P + b) a = T ∧ award E P b - award E (P + a) b = T ∧
      (∀ x c, award E (P + a + b + x) c = award E (P + b + a + x) c) ∧
      (0 < T ↔ 0 < a ∧ 0 < b ∧ 0 < r ∧ r < a + b) := by
  intro r T
  have diff (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      award E P x - award E (P + y) x = max 0 (min x (min y (min r (x + y - r)))) := by
    dsimp [award, r]; simp only [max_def, min_def]; split_ifs <;> linarith
  refine ⟨diff a b ha hb, ?_, ?_, ?_⟩
  · rw [diff b a hb ha]; dsimp only [T]; rw [add_comm b a, min_left_comm b a]
  · intro x c; congr 1; ring
  · simp [T, lt_max_iff, lt_min_iff, sub_pos]

/-- **Reversal exchanges awards and unpaid claims.** Let $a\ge0$ and let $C$ and $E$ be real.
Take a finite family of real prefix totals $P_i$ and suffix totals $S_i$ with
$P_i+a+S_i=C$ for every $i$, and real weights $w_i$ with $\sum_i w_i=1$ (signed weights are
allowed). Then for every $i$,
$\mathrm{award}(E,P_i,a)+\mathrm{award}(C-E,S_i,a)=a$, and
$\sum_i w_i\,\mathrm{award}(E,P_i,a)+\sum_i w_i\,\mathrm{award}(C-E,S_i,a)=a$.
When the $w_i$ are nonnegative weights on arrival orders, with each reversed order inheriting
its partner's weight, this says that the mean awards at the estates $E$ and $C-E$ sum to the
full claim.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 11 Notes, p. 203, averages payouts over
arrival orders. Complementary-estate duality via reversal is proved here. -/
theorem reverse_mean {I : Type*} [Fintype I] (a E C : ℝ) (ha : 0 ≤ a) (P S w : I → ℝ)
    (hC : ∀ i, P i + a + S i = C) (mass : (∑ i, w i) = 1) :
    (∀ i, award E (P i) a + award (C - E) (S i) a = a) ∧
      (∑ i, w i * award E (P i) a) + (∑ i, w i * award (C - E) (S i) a) = a := by
  have eq (i : I) : award E (P i) a + award (C - E) (S i) a = a := by
    dsimp [award]; simp only [min_def, max_def]; split_ifs <;> linarith [hC i]
  refine ⟨eq, ?_⟩; rw [← Finset.sum_add_distrib]; simp_rw [← mul_add, eq]
  rw [← Finset.sum_mul, mass, one_mul]

end MathlibExt.GameTheory.PriorityTransfer
