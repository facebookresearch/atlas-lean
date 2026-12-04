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

Separate posted-price revenue depends only on the two marginal laws; the bundle tail uses
the joint law. Neither calculation assumes independence. The weights represent a probability
law when they are nonnegative and sum to one, and goods have nonnegative values. The finite-sum
identity itself holds for real weights. A buyer whose value equals the posted price buys.

Source: Hart and Nisan, *Approximate Revenue Maximization with Multiple Items*,
arXiv:1204.1846v2, §§1–2 (separate and bundled auctions).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.TwoGoodPrices

open FiniteMonopolyRevenue

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Revenue of separate posted prices with joint weights `w`. -/
noncomputable def separate (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) (p q : ℝ) : ℝ :=
  ∑ x, ∑ y, w x y * (postedPayment p (v x) + postedPayment q (u y))

/-- Revenue of offering only the pair, at a single price. -/
noncomputable def bundled (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) (p : ℝ) : ℝ :=
  ∑ x, ∑ y, w x y * postedPayment p (v x + u y)

/-- Separate posted-price revenue is the sum of the marginal posted revenues. -/
theorem separate_eq_marginal_sum (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) (p q : ℝ) :
    separate w v u p q = (∑ x, (∑ y, w x y) * postedPayment p (v x)) +
      ∑ y, (∑ x, w x y) * postedPayment q (u y) := by
  simp only [separate, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_comm

/-- The attainable revenues from nonnegative separate prices. -/
def separateRevenues (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) : Set ℝ :=
  {r | ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ separate w v u p q = r}

/-- The attainable revenues from one nonnegative price for the pair. -/
def bundleRevenues (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) : Set ℝ :=
  {r | ∃ p : ℝ, 0 ≤ p ∧ bundled w v u p = r}

/-- Best separate-pricing revenue for a finite joint law. -/
noncomputable def srev (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) : ℝ :=
  sSup (separateRevenues w v u)

/-- Best pure-bundle revenue for a finite joint law. -/
noncomputable def brev (w : X → Y → ℝ) (v : X → ℝ) (u : Y → ℝ) : ℝ :=
  sSup (bundleRevenues w v u)

/-- Preserving both marginals preserves the entire separate-pricing revenue curve. -/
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

/-- For nonnegative weights the separate-price optimum is attained by a pair of marginal
monopoly prices. No independence or positivity of all supported masses is required. -/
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

/-- For nonnegative weights an optimal pure bundle price is attained, even with correlated
coordinates. It sells also at equality. -/
theorem exists_greatest_bundle (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y) (v : X → ℝ)
    (u : Y → ℝ) : ∃ p, 0 ≤ p ∧ IsGreatest (bundleRevenues w v u) (bundled w v u p) := by
  obtain ⟨p, hp, _, hmax⟩ := exists_optimal_postedPrice (fun z : X × Y ↦ v z.1 + u z.2)
    (mass := fun z ↦ w z.1 z.2) (fun z ↦ hw z.1 z.2)
  refine ⟨p, hp, ⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨p', hp', rfl⟩
  simpa only [scalar_bundle] using hmax p' hp'

/-- The supremum over separate prices is itself an attainable revenue. -/
theorem srev_mem (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y) (v : X → ℝ) (u : Y → ℝ) :
    srev w v u ∈ separateRevenues w v u := by
  obtain ⟨p, q, _, _, h⟩ := exists_greatest_separate w hw v u
  unfold srev
  rw [h.isLUB.csSup_eq ⟨_, h.1⟩]
  exact h.1

/-- The supremum over bundle prices is itself an attainable revenue. -/
theorem brev_mem (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y) (v : X → ℝ) (u : Y → ℝ) :
    brev w v u ∈ bundleRevenues w v u := by
  obtain ⟨p, _, h⟩ := exists_greatest_bundle w hw v u
  unfold brev
  rw [h.isLUB.csSup_eq ⟨_, h.1⟩]
  exact h.1

end MathlibExt.GameTheory.MechanismDesign.TwoGoodPrices
