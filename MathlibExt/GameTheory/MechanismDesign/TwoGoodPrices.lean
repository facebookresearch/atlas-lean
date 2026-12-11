/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import MathlibExt.GameTheory.MechanismDesign.FiniteMonopolyRevenue
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Separate posted prices and a pure bundle for two goods

Separate posted-price revenue depends only on the two marginal laws; bundle revenue depends on
how often the sum of the two values reaches the bundle price. No independence is assumed. Both
objectives are weighted payment totals for arbitrary real weights. They are expected revenues
when the weights are nonnegative and sum to one. A buyer buys at equality. The attainment
results below require nonnegative weights but do not require normalization or nonnegative values.

Source: Hart and Nisan, *Approximate Revenue Maximization with Multiple Items*,
arXiv:1204.1846v2, §§1–2 (separate and bundled auctions).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.TwoGoodPrices

open FiniteMonopolyRevenue

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Sum, with weights `w x y`, of the two payments at separate prices `p` and `q`. A good is
bought when its value reaches its price. For a probability law this is expected revenue. -/
noncomputable def separate (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) (p q : ℝ) : ℝ :=
  ∑ x, ∑ y, w x y * (postedPayment p (v x) + postedPayment q (u y))

/-- Weighted payment total from selling both goods at `p`: a type pays `p` if its combined
value is at least `p`, and zero otherwise. For a probability law this is expected revenue. -/
noncomputable def bundled (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) (p : ℝ) : ℝ :=
  ∑ x, ∑ y, w x y * postedPayment p (v x + u y)

/-- At any separate prices, the joint weighted payment total equals the first good's payment
weighted by the row sums plus the second good's payment weighted by the column sums. -/
theorem separate_eq_marginal_sum (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) (p q : ℝ) :
    separate w v u p q = (∑ x, (∑ y, w x y) * postedPayment p (v x)) +
      ∑ y, (∑ x, w x y) * postedPayment q (u y) := by
  simp only [separate, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_comm

/-- Weighted totals attainable by posting two nonnegative prices, one for each good. -/
def separateRevenues (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) : Set ℝ :=
  {r | ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ separate w v u p q = r}

/-- Weighted totals attainable by posting one nonnegative price for the pair. -/
def bundleRevenues (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) : Set ℝ :=
  {r | ∃ p : ℝ, 0 ≤ p ∧ bundled w v u p = r}

/-- Supremum of the weighted totals over all nonnegative pairs of separate prices.
For a joint probability law this is the separate posted-price revenue benchmark. -/
noncomputable def srev (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) : ℝ :=
  sSup (separateRevenues w v u)

/-- Supremum of the weighted totals over all nonnegative prices for the pair.
For a joint probability law this is the pure-bundling revenue benchmark. -/
noncomputable def brev (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) : ℝ :=
  sSup (bundleRevenues w v u)

/-- Two weight arrays with equal row sums and equal column sums give the same separate-sale
payment total at every pair of prices. Neither array has to be a probability law. -/
theorem separate_eq_of_marginals {w w' : X → Y → ℝ}
    (hx : ∀ x, ∑ y, w x y = ∑ y, w' x y) (hy : ∀ y, ∑ x, w x y = ∑ x, w' x y)
    (v : X → ℝ) (u : Y → ℝ) (p q : ℝ) : separate w v u p q = separate w' v u p q := by
  simp only [separate_eq_marginal_sum, hx, hy]

private theorem scalar_marginals (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) (p q : ℝ) :
    separate w v u p q = postedRevenue v (fun x ↦ ∑ y, w x y) p +
      postedRevenue u (fun y ↦ ∑ x, w x y) q := by
  rw [← expectedPayment_postedPayment, ← expectedPayment_postedPayment]
  exact separate_eq_marginal_sum w v u p q

private theorem scalar_bundle (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) (p : ℝ) :
    bundled w v u p = postedRevenue (fun z : X × Y ↦ v z.1 + u z.2) (fun z ↦ w z.1 z.2) p := by
  rw [← expectedPayment_postedPayment, expectedPayment, Fintype.sum_prod_type]
  rfl

/-- With nonnegative weights on finitely many type pairs, some nonnegative pair of separate
prices attains the greatest weighted payment total. Independence is not required. -/
theorem exists_greatest_separate (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y) (v : X → ℝ)
    (u : Y → ℝ) : ∃ p q, 0 ≤ p ∧ 0 ≤ q ∧ IsGreatest (separateRevenues w v u)
      (separate w v u p q) := by
  obtain ⟨p, hp, _, hmax⟩ := exists_optimal_postedPrice v (mass := fun x ↦ ∑ y, w x y)
    (fun x ↦ Finset.sum_nonneg fun y _ ↦ hw x y)
  obtain ⟨q, hq, _, hmax'⟩ := exists_optimal_postedPrice u (mass := fun y ↦ ∑ x, w x y)
    (fun y ↦ Finset.sum_nonneg fun x _ ↦ hw x y)
  refine ⟨p, q, hp, hq, ⟨p, q, hp, hq, rfl⟩, ?_⟩
  rintro _ ⟨p', q', hp', hq', rfl⟩
  simpa only [scalar_marginals] using add_le_add (hmax p' hp') (hmax' q' hq')

/-- With nonnegative weights on finitely many type pairs, some nonnegative bundle price attains
the greatest weighted payment total over all nonnegative bundle prices. -/
theorem exists_greatest_bundle (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y) (v : X → ℝ)
    (u : Y → ℝ) : ∃ p, 0 ≤ p ∧ IsGreatest (bundleRevenues w v u) (bundled w v u p) := by
  obtain ⟨p, hp, _, hmax⟩ := exists_optimal_postedPrice (fun z : X × Y ↦ v z.1 + u z.2)
    (mass := fun z ↦ w z.1 z.2) (fun z ↦ hw z.1 z.2)
  refine ⟨p, hp, ⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨p', hp', rfl⟩
  simpa only [scalar_bundle] using hmax p' hp'

/-- For finite type sets and nonnegative weights, some nonnegative pair of separate prices
has weighted payment total exactly `srev w v u`. -/
theorem srev_mem (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y) (v : X → ℝ) (u : Y → ℝ) :
    srev w v u ∈ separateRevenues w v u := by
  obtain ⟨p, q, _, _, h⟩ := exists_greatest_separate w hw v u
  unfold srev
  rw [h.isLUB.csSup_eq ⟨_, h.1⟩]
  exact h.1

/-- For finite type sets and nonnegative weights, some nonnegative price for the pair
has weighted payment total exactly `brev w v u`. -/
theorem brev_mem (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y) (v : X → ℝ) (u : Y → ℝ) :
    brev w v u ∈ bundleRevenues w v u := by
  obtain ⟨p, _, h⟩ := exists_greatest_bundle w hw v u
  unfold brev
  rw [h.isLUB.csSup_eq ⟨_, h.1⟩]
  exact h.1

end MathlibExt.GameTheory.MechanismDesign.TwoGoodPrices
