/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.PersonalizedSequentialPostedPrice
public import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice

/-!
# Personalized and common-price sequential posted prices agree at a common price

`MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPrice σ p` offers the
item to the bidders in the order `σ` at personal prices `p`, ties accepted.
`MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice.mechanism p A` offers it in the
order of the index type at one posted price `p`, accepting the bids in `A`. This module compares
them when every personal price is `p` and `A = [p, ∞)`, so that a bid equal to `p` accepts in
both.

* `isFirstAcceptor_const_iff_accepts`: bidder `i` is the first acceptor of the personalized
  offers in order `σ` exactly when position `σ.symm i` is the first accepting position once the
  bids are listed in offer order, `b ∘ σ`.
* `sum_pay_const_eq_threshold_revenue`: both mechanisms collect the same revenue at every bid
  profile and in every order.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- At a common price, an arbitrary-order offer selects the first bidder in the inclusive
acceptance set after bids are placed in offer order. -/
theorem isFirstAcceptor_const_iff_accepts {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : ℝ)
    (b : Fin n → ℝ) (i : Fin n) :
    IsFirstAcceptor σ (fun _ => p) b i ↔
      SequentialPostedPrice.Accepts (Set.Ici p) (b ∘ σ) (σ.symm i) := by
  rw [isFirstAcceptor_iff_perm, isFirstAcceptor_one_iff]
  simp only [Function.comp_apply, Equiv.apply_symm_apply, SequentialPostedPrice.Accepts,
    Set.mem_Ici, not_le]

/-- At a common price with ties accepted, the posted-price mechanisms collect the same
revenue at every bid profile, regardless of the order used for the personal offers. -/
theorem sum_pay_const_eq_threshold_revenue {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : ℝ)
    (b : Fin n → ℝ) :
    ∑ i, (sequentialPostedPrice σ (fun _ => p)).pay b i =
      SequentialPostedPrice.revenue p (Set.Ici p) b := by
  classical
  simp only [sum_pay_sequentialPostedPrice_const, SequentialPostedPrice.revenue_eq, Set.mem_Ici]

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
