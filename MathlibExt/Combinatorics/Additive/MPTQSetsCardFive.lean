/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MPTQSets
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Combinatorics.Additive.MPTQSetsOneNegative
import MathlibExt.Combinatorics.Additive.MPTQSetsTwoNegative

/-!
# Five-element sets with more products than quotients

For the same-sign case we apply `Real.log` and compare the sumset and difference set of five
reals. We count the ordered equal-sum and equal-difference quadruples in two ways. Reflection
handles a sum with five representations or at most four positive differences. Otherwise a
repeated positive difference of sufficiently high multiplicity yields a three-term arithmetic
progression, whose midpoint sharpens the bound on the number of sums.

## References

* Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*, INTEGERS 24
  (2024), Article A96, Theorem 3 (the result) and Lemmas 4 and 5 (the mixed-sign cases).
  https://math.colgate.edu/~integers/y96/y96.pdf

The additive-energy argument here gives the five-element same-sign case directly, without
using the stronger minimum-cardinality theorem for positive reals cited in the article.
-/

noncomputable section

namespace AtlasMPTQFive

open scoped Pointwise

private def pairSum (p : ℝ × ℝ) : ℝ := p.1 + p.2
private def pairDiff (p : ℝ × ℝ) : ℝ := p.1 - p.2

private def fiber {α β : Type*} [DecidableEq β] (p : Finset α) (f : α → β) (x : β) :
    Finset α := p.filter fun a ↦ f a = x

private theorem sum_fiber_sq_eq_collision_card {α β : Type*} [DecidableEq β]
    (p : Finset α) (f : α → β) :
    ∑ x ∈ p.image f, (fiber p f x).card ^ 2 =
      ((p ×ˢ p).filter fun a ↦ f a.1 = f a.2).card := by
  classical
  let q := (p ×ˢ p).filter fun a ↦ f a.1 = f a.2
  let g (a : α × α) := f a.1
  have hmap : ∀ a ∈ q, g a ∈ p.image f := by
    intro a ha
    exact Finset.mem_image_of_mem f (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
  have hf := Finset.sum_card_fiberwise_eq_card_filter q (p.image f) g
  rw [Finset.filter_eq_self.mpr hmap] at hf
  change (∑ x ∈ p.image f, (fiber p f x).card ^ 2) = q.card
  rw [← hf]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : (q.filter fun a ↦ g a = x) = fiber p f x ×ˢ fiber p f x := by
    ext a
    simp only [q, g, fiber, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, he⟩, hx⟩
      exact ⟨⟨ha, hx⟩, hb, he.symm.trans hx⟩
    · rintro ⟨⟨ha, hax⟩, hb, hbx⟩
      exact ⟨⟨⟨ha, hb⟩, hax.trans hbx.symm⟩, hax⟩
  rw [h, Finset.card_product, pow_two]

private theorem sum_sq_eq_diff_sq (A : Finset ℝ) :
    let P := A ×ˢ A
    ∑ x ∈ P.image pairSum, (fiber P pairSum x).card ^ 2 =
      ∑ d ∈ P.image pairDiff, (fiber P pairDiff d).card ^ 2 := by
  classical
  intro P
  rw [sum_fiber_sq_eq_collision_card, sum_fiber_sq_eq_collision_card]
  refine Finset.card_bij'
    (fun p _ ↦ ((p.1.1, p.2.1), (p.2.2, p.1.2)))
    (fun p _ ↦ ((p.1.1, p.2.2), (p.1.2, p.2.1))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hm
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp h₁
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp h₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha, hc⟩, Finset.mem_product.mpr ⟨hd, hb⟩⟩, ?_⟩
    change a + b = c + d at he
    change a - c = d - b
    linarith only [he]
  · rintro ⟨⟨a, c⟩, ⟨d, b⟩⟩ hp
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hm
    obtain ⟨ha, hc⟩ := Finset.mem_product.mp h₁
    obtain ⟨hd, hb⟩ := Finset.mem_product.mp h₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha, hb⟩, Finset.mem_product.mpr ⟨hc, hd⟩⟩, ?_⟩
    change a - c = d - b at he
    change a + b = c + d
    linarith only [he]
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    rfl
  · rintro ⟨⟨a, c⟩, ⟨d, b⟩⟩ _
    rfl

private theorem image_pairSum (A : Finset ℝ) : (A ×ˢ A).image pairSum = A + A := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_add.mpr ⟨a, ha, b, hb, rfl⟩
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp h
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

private theorem image_pairDiff (A : Finset ℝ) : (A ×ˢ A).image pairDiff = A - A := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp h
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

private theorem card_sum_eq_diff_of_reflection {A : Finset ℝ} (c : ℝ)
    (hc : ∀ a ∈ A, c - a ∈ A) : (A + A).card = (A - A).card := by
  classical
  have h : (A - A).image (fun d ↦ d + c) = A + A := by
    ext z
    simp only [Finset.mem_image, Finset.mem_add, Finset.mem_sub]
    constructor
    · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, c - b, hc b hb, by ring⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a - (c - b), ⟨a, ha, c - b, hc b hb, rfl⟩, by ring⟩
  rw [← h, Finset.card_image_of_injective]
  exact fun a b e ↦ add_right_cancel e

end AtlasMPTQFive

namespace AtlasMPTQFive

private def lowerPairs (p : Finset (ℝ × ℝ)) := p.filter fun a ↦ a.2 < a.1
private def equalPairs (p : Finset (ℝ × ℝ)) := p.filter fun a ↦ a.1 = a.2

private theorem card_split_of_swap (P : Finset (ℝ × ℝ))
    (hP : ∀ a ∈ P, a.swap ∈ P) :
    P.card = 2 * (lowerPairs P).card + (equalPairs P).card := by
  classical
  let U := P.filter fun a ↦ a.1 < a.2
  have hcard : (lowerPairs P).card = U.card := by
    refine Finset.card_bij' (fun a _ ↦ a.swap) (fun a _ ↦ a.swap) ?_ ?_ ?_ ?_
    · intro a h
      obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hP a ha, hlt⟩
    · intro a h
      obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hP a ha, hlt⟩
    · intro a _; cases a; rfl
    · intro a _; cases a; rfl
  have hdisj : Disjoint U (equalPairs P) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    exact (Finset.mem_filter.mp ha).2.ne (Finset.mem_filter.mp hb).2
  have hpartition : (P.filter fun a ↦ ¬ a.2 < a.1) = U ∪ equalPairs P := by
    ext a
    simp only [U, equalPairs, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨ha, hle⟩
      rcases lt_or_eq_of_le (le_of_not_gt hle) with h | h
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨ha, h⟩
    · rintro (⟨ha, h⟩ | ⟨ha, h⟩)
      · exact ⟨ha, h.asymm⟩
      · exact ⟨ha, by simp [h]⟩
  have hn := Finset.card_filter_add_card_filter_not (s := P) (fun a ↦ a.2 < a.1)
  change (lowerPairs P).card + (P.filter fun a ↦ ¬ a.2 < a.1).card = P.card at hn
  rw [hpartition, Finset.card_union_of_disjoint hdisj, ← hcard] at hn
  omega

private theorem card_equalPairs_product (A : Finset ℝ) :
    (equalPairs (A ×ˢ A)).card = A.card := by
  classical
  refine Finset.card_bij' (fun a _ ↦ a.1) (fun a _ ↦ (a, a)) ?_ ?_ ?_ ?_
  · intro a h
    exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  · intro a h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h, h⟩, rfl⟩
  · rintro ⟨a, b⟩ h
    exact Prod.ext rfl (Finset.mem_filter.mp h).2
  · intro a _; rfl

private theorem card_lowerPairs_product {A : Finset ℝ} (hA : A.card = 5) :
    (lowerPairs (A ×ˢ A)).card = 10 := by
  have h := card_split_of_swap (A ×ˢ A) (by
    intro a ha
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp ha
    exact Finset.mem_product.mpr ⟨hb, ha⟩)
  rw [Finset.card_product, card_equalPairs_product, hA] at h
  omega

private theorem double_eq_of_mem_equal_sum {A : Finset ℝ} {s : ℝ} {a : ℝ × ℝ}
    (ha : a ∈ equalPairs (fiber (A ×ˢ A) pairSum s)) : 2 * a.1 = s := by
  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  change a.1 + a.2 = s at h
  rw [← (Finset.mem_filter.mp ha).2] at h
  linarith only [h]

private theorem card_equal_sum_le_one (A : Finset ℝ) (s : ℝ) :
    (equalPairs (fiber (A ×ˢ A) pairSum s)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  have he := double_eq_of_mem_equal_sum ha
  have he' := double_eq_of_mem_equal_sum hb
  have h₁ : a.1 = b.1 := by linarith only [he, he']
  exact Prod.ext h₁ ((Finset.mem_filter.mp ha).2.symm.trans
    (h₁.trans (Finset.mem_filter.mp hb).2))

/-- The first coordinate is injective on the pairs in `P` whose sum is `s`. -/
private theorem injOn_fst_fiber_pairSum (P : Finset (ℝ × ℝ)) (s : ℝ) :
    Set.InjOn Prod.fst (fiber P pairSum s : Set (ℝ × ℝ)) := by
  refine (Set.fst_injOn_graph (s := Set.univ) (f := fun x : ℝ ↦ s - x)).mono fun a ha ↦ ?_
  have ha' : a.1 + a.2 = s := (Finset.mem_filter.mp ha).2
  exact Set.mem_graphOn.mpr ⟨Set.mem_univ _, by linarith only [ha']⟩

private theorem card_sum_fiber_le (A : Finset ℝ) (s : ℝ) :
    (fiber (A ×ˢ A) pairSum s).card ≤ A.card := by
  refine Finset.card_le_card_of_injOn Prod.fst ?_ (injOn_fst_fiber_pairSum (A ×ˢ A) s)
  intro p hp
  exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1

private theorem reflection_of_card_sum_fiber_eq {A : Finset ℝ} {s : ℝ}
    (h : (fiber (A ×ˢ A) pairSum s).card = A.card) : ∀ a ∈ A, s - a ∈ A := by
  classical
  let P := fiber (A ×ˢ A) pairSum s
  have hsub : P.image Prod.fst ⊆ A := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hcov := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injOn (injOn_fst_fiber_pairSum (A ×ˢ A) s), h])
  intro a ha
  have hImg : a ∈ P.image Prod.fst := by rw [hcov]; exact ha
  obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp hImg
  have he := (Finset.mem_filter.mp hp).2
  change p.1 + p.2 = s at he
  rw [← hpa, show s - p.1 = p.2 by linarith only [he]]
  exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2

end AtlasMPTQFive

namespace AtlasMPTQFive

open scoped Pointwise

private def posDiffs (A : Finset ℝ) := (A - A).filter fun d ↦ 0 < d

private theorem sum_posDiff_fibers_eq_lowerPairs (A : Finset ℝ) :
    ∑ d ∈ posDiffs A, (fiber (A ×ˢ A) pairDiff d).card = (lowerPairs (A ×ˢ A)).card := by
  classical
  rw [show (∑ d ∈ posDiffs A, (fiber (A ×ˢ A) pairDiff d).card) =
      ((A ×ˢ A).filter fun p ↦ pairDiff p ∈ posDiffs A).card from
    Finset.sum_card_fiberwise_eq_card_filter _ _ _]
  rw [show ((A ×ˢ A).filter fun p ↦ pairDiff p ∈ posDiffs A) = lowerPairs (A ×ˢ A) by
    ext p
    simp only [lowerPairs, Finset.mem_filter, posDiffs]
    constructor
    · rintro ⟨hp, _, hz⟩
      exact ⟨hp, sub_pos.mp hz⟩
    · rintro ⟨hp, hp'⟩
      have h := Finset.mem_image_of_mem pairDiff hp
      rw [image_pairDiff] at h
      exact ⟨hp, h, sub_pos.mpr hp'⟩]
private theorem sum_posDiff_fibers {A : Finset ℝ} (hA : A.card = 5) :
    ∑ d ∈ posDiffs A, (fiber (A ×ˢ A) pairDiff d).card = 10 :=
  (sum_posDiff_fibers_eq_lowerPairs A).trans (card_lowerPairs_product hA)

private theorem map_neg_posDiffs (A : Finset ℝ) :
    (posDiffs A).map (Equiv.neg ℝ).toEmbedding = (A - A).filter fun d ↦ d < 0 := by
  classical
  ext z
  simp only [posDiffs, Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply, Equiv.neg_apply]
  constructor
  · rintro ⟨d, ⟨hd, hd₀⟩, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hd
    exact ⟨Finset.mem_sub.mpr ⟨b, hb, a, ha, by ring⟩, neg_lt_zero.mpr hd₀⟩
  · rintro ⟨hz, hz₀⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hz
    refine ⟨b - a, ⟨Finset.mem_sub.mpr ⟨b, hb, a, ha, rfl⟩, by linarith only [hz₀]⟩, ?_⟩
    ring

private theorem diff_support_partition {A : Finset ℝ} (hA : A.Nonempty) :
    (A - A).filter (fun d ↦ ¬ 0 < d) = ((A - A).filter fun d ↦ d < 0) ∪ {0} := by
  classical
  ext z
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, hp⟩
    rcases lt_or_eq_of_le (le_of_not_gt hp) with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr h
  · rintro (⟨h, hp⟩ | rfl)
    · exact ⟨h, hp.asymm⟩
    · obtain ⟨x, hx⟩ := hA
      exact ⟨Finset.mem_sub.mpr ⟨x, hx, x, hx, sub_self x⟩, lt_irrefl 0⟩

private theorem neg_diff_disjoint_zero (A : Finset ℝ) :
    Disjoint ((A - A).filter fun d ↦ d < 0) {0} := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hzero
  have h := (Finset.mem_filter.mp hd).2
  rw [Finset.mem_singleton.mp hzero] at h
  exact (lt_irrefl 0) h

/-- For a nonempty set `A` and a function `g` with `g (-d) = g d` for all `d`, the sum of `g`
over `A - A` is `g 0` plus twice the sum of `g` over the positive differences. -/
private theorem sum_diff_eq_of_even {A : Finset ℝ} (hA : A.Nonempty) (g : ℝ → ℕ)
    (hg : ∀ d, g (-d) = g d) :
    ∑ d ∈ A - A, g d = g 0 + 2 * ∑ d ∈ posDiffs A, g d := by
  have h := Finset.sum_filter_add_sum_filter_not (s := A - A) (fun d ↦ 0 < d) g
  rw [diff_support_partition hA, Finset.sum_union (neg_diff_disjoint_zero A), Finset.sum_singleton,
    ← map_neg_posDiffs, Finset.sum_map] at h
  simp only [Equiv.toEmbedding_apply, Equiv.neg_apply, hg] at h
  change (∑ d ∈ posDiffs A, g d) + ((∑ d ∈ posDiffs A, g d) + g 0) = ∑ d ∈ A - A, g d at h
  omega

private theorem card_diff_eq_twice_pos_add_one {A : Finset ℝ} (hA : A.Nonempty) :
    (A - A).card = 2 * (posDiffs A).card + 1 := by
  have h := sum_diff_eq_of_even hA (fun _ ↦ 1) fun _ ↦ rfl
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  omega

private theorem card_diff_fiber_neg (A : Finset ℝ) (d : ℝ) :
    (fiber (A ×ˢ A) pairDiff (-d)).card = (fiber (A ×ˢ A) pairDiff d).card := by
  classical
  refine Finset.card_bij' (fun a _ ↦ a.swap) (fun a _ ↦ a.swap) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hab, he⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by
      dsimp [pairDiff] at he ⊢; linarith only [he]⟩
  · intro a ha
    obtain ⟨hab, he⟩ := Finset.mem_filter.mp ha
    have ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by
      dsimp [pairDiff] at he ⊢; linarith only [he]⟩
  · intro a _; cases a; rfl
  · intro a _; cases a; rfl

private theorem card_zero_diff_fiber (A : Finset ℝ) :
    (fiber (A ×ˢ A) pairDiff 0).card = A.card := by
  have he : fiber (A ×ˢ A) pairDiff 0 = equalPairs (A ×ˢ A) := by
    ext a; simp [fiber, pairDiff, equalPairs, sub_eq_zero]
  rw [he, card_equalPairs_product]

private theorem diff_energy_eq (A : Finset ℝ) (hA : A.Nonempty) :
    ∑ d ∈ A - A, (fiber (A ×ˢ A) pairDiff d).card ^ 2 =
      A.card ^ 2 + 2 * ∑ d ∈ posDiffs A, (fiber (A ×ˢ A) pairDiff d).card ^ 2 := by
  rw [sum_diff_eq_of_even hA (fun d ↦ (fiber (A ×ˢ A) pairDiff d).card ^ 2)
    fun d ↦ by rw [card_diff_fiber_neg], card_zero_diff_fiber]

end AtlasMPTQFive

namespace AtlasMPTQFive

open scoped Pointwise

private theorem sum_fiber_card_of_mapsTo {α β : Type*} [DecidableEq β]
    (p : Finset α) (s : Finset β) (f : α → β) (h : ∀ x ∈ p, f x ∈ s) :
    ∑ y ∈ s, (fiber p f y).card = p.card := by
  classical
  have hg := Finset.sum_card_fiberwise_eq_card_filter p s f
  rw [Finset.filter_eq_self.mpr h] at hg
  exact hg

private def sumEnergy (A : Finset ℝ) :=
  ∑ s ∈ A + A, (fiber (A ×ˢ A) pairSum s).card ^ 2

private theorem sum_fiber_partition (A : Finset ℝ) (s : ℝ) :
    let p := fiber (A ×ˢ A) pairSum s
    p.card = 2 * (lowerPairs p).card + (equalPairs p).card := by
  intro p
  apply card_split_of_swap
  intro a ha
  obtain ⟨hab, he⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by
    simpa [pairSum, add_comm] using he⟩

private theorem sum_energy_upper {A T : Finset ℝ} (hA : A.card = 5) (hT : T ⊆ A + A)
    (hNoSym : ¬ ∃ c : ℝ, ∀ a ∈ A, c - a ∈ A)
    (hSpecial : ∀ s ∈ T, (equalPairs (fiber (A ×ˢ A) pairSum s)).Nonempty ∧
      (lowerPairs (fiber (A ×ˢ A) pairSum s)).Nonempty) :
    sumEnergy A + 8 * (A + A).card + 4 * T.card ≤ 165 := by
  classical
  let p := A ×ˢ A
  let P (s : ℝ) := fiber p pairSum s
  let r (s : ℝ) := (P s).card
  let l (s : ℝ) := (lowerPairs (P s)).card
  let z (s : ℝ) := (equalPairs (P s)).card
  have hmap : ∀ a ∈ p, pairSum a ∈ A + A := by
    intro a ha
    rw [← image_pairSum]
    exact Finset.mem_image_of_mem pairSum ha
  have hfilter (q : ℝ × ℝ → Prop) [DecidablePred q] :
      ∑ s ∈ A + A, ((P s).filter q).card = (p.filter q).card := by
    have he (s : ℝ) : (P s).filter q = fiber (p.filter q) pairSum s :=
      Finset.filter_comm (fun a ↦ pairSum a = s) q p
    simp only [he]
    have hm : ∀ a ∈ p.filter q, pairSum a ∈ A + A := fun a ha ↦
      hmap a (Finset.mem_filter.mp ha).1
    exact sum_fiber_card_of_mapsTo (p.filter q) _ pairSum hm
  have hl : ∑ s ∈ A + A, l s = 10 :=
    (hfilter fun a ↦ a.2 < a.1).trans (card_lowerPairs_product hA)
  have hz : ∑ s ∈ A + A, z s = 5 :=
    (hfilter fun a ↦ a.1 = a.2).trans ((card_equalPairs_product A).trans hA)
  have hloc (s : ℝ) (hs : s ∈ A + A) :
      r s ^ 2 + 3 * z s + 8 + (if s ∈ T then 4 else 0) ≤ 12 * (l s + z s) := by
    have hcount : r s = 2 * l s + z s := sum_fiber_partition A s
    have hz₁ : z s ≤ 1 := card_equal_sum_le_one A s
    have hr₁ : 1 ≤ r s := by
      rw [← image_pairSum] at hs
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hs
      exact Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, he⟩⟩
    have hr₄ : r s ≤ 4 := by
      have hle : r s ≤ A.card := card_sum_fiber_le A s
      by_contra! hn
      have he : r s = A.card := by omega
      exact hNoSym ⟨s, reflection_of_card_sum_fiber_eq he⟩
    have hl₂ : l s ≤ 2 := by omega
    by_cases ht : s ∈ T
    · have hsp := hSpecial s ht
      have hl₁ : 1 ≤ l s := Finset.one_le_card.mpr hsp.2
      have hz₂ : 1 ≤ z s := Finset.one_le_card.mpr hsp.1
      have heL : l s = 1 := by omega
      have heZ : z s = 1 := by omega
      have heR : r s = 3 := by omega
      simp [ht, heL, heZ, heR]
    · simp only [ite_eq_right ht, add_zero]
      rw [hcount]
      interval_cases hL : l s <;> interval_cases hZ : z s <;> norm_num [hL, hZ] at *
      omega
  have hbonus : ∑ s ∈ A + A, (if s ∈ T then 4 else 0) = 4 * T.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
  have h := Finset.sum_le_sum hloc
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  change sumEnergy A + 3 * (∑ s ∈ A + A, z s) + (A + A).card * 8 +
      (∑ s ∈ A + A, (if s ∈ T then 4 else 0)) ≤
      12 * ((∑ s ∈ A + A, l s) + (∑ s ∈ A + A, z s)) at h
  rw [hl, hz, hbonus] at h
  omega

end AtlasMPTQFive

namespace AtlasMPTQFive

open scoped Pointwise

private theorem min_posDiffs_subset {A : Finset ℝ} (hA : A.Nonempty) :
    ((A.erase (A.min' hA)).image fun a ↦ a - A.min' hA) ⊆ posDiffs A := by
  classical
  intro z hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
  have hlo := A.min'_mem hA
  exact Finset.mem_filter.mpr ⟨Finset.mem_sub.mpr ⟨a, ha, _, hlo, rfl⟩,
    sub_pos.mpr ((A.min'_le _ ha).lt_of_ne hne.symm)⟩

private theorem reflection_of_posDiffs_card_le_four {A : Finset ℝ} (hA : A.card = 5)
    (hd : (posDiffs A).card ≤ 4) : ∃ c : ℝ, ∀ a ∈ A, c - a ∈ A := by
  classical
  have hn : A.Nonempty := Finset.card_pos.mp (by omega)
  let lo := A.min' hn
  let hi := A.max' hn
  have hlo : lo ∈ A := A.min'_mem hn
  have hhi : hi ∈ A := A.max'_mem hn
  have hcard : ((A.erase lo).image fun a ↦ a - lo).card = 4 := by
    have hf : Function.Injective (fun a : ℝ ↦ a - lo) := by
      intro a b he
      linarith only [he]
    rw [Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem hlo, hA]
  have he : ((A.erase lo).image fun a ↦ a - lo) = posDiffs A :=
    Finset.eq_of_subset_of_card_le (min_posDiffs_subset hn) (hcard ▸ hd)
  refine ⟨hi + lo, ?_⟩
  intro a ha
  by_cases h : a = hi
  · rwa [h, add_sub_cancel_left]
  have hx : hi - a ∈ posDiffs A := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_sub.mpr ⟨hi, hhi, a, ha, rfl⟩,
      sub_pos.mpr ((A.le_max' _ ha).lt_of_ne h)⟩
  rw [← he] at hx
  obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hx
  rw [show hi + lo - a = b by linarith only [heq]]
  exact Finset.mem_of_mem_erase hb

private theorem exists_posDiff_fiber_card_eq_one {A : Finset ℝ} (hA : A.card = 5) :
    ∃ d ∈ posDiffs A, (fiber (A ×ˢ A) pairDiff d).card = 1 := by
  classical
  have hn : A.Nonempty := Finset.card_pos.mp (by omega)
  let lo := A.min' hn
  let hi := A.max' hn
  have hlo : lo ∈ A := A.min'_mem hn
  have hhi : hi ∈ A := A.max'_mem hn
  have hlt : lo < hi := by
    refine (A.min'_le _ hhi).lt_of_ne ?_
    intro he
    have hsub : A ⊆ {lo} := by
      intro a ha
      refine Finset.mem_singleton.mpr ?_
      have hf : a ≤ hi := A.le_max' _ ha
      have hg : lo ≤ a := A.min'_le _ ha
      have he' : lo = hi := he
      exact le_antisymm (by rw [he']; exact hf) hg
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton, hA] at hc
    omega
  refine ⟨hi - lo, Finset.mem_filter.mpr ⟨?_, sub_pos.mpr hlt⟩, ?_⟩
  · exact Finset.mem_sub.mpr ⟨hi, hhi, lo, hlo, rfl⟩
  have he : fiber (A ×ˢ A) pairDiff (hi - lo) = {(hi, lo)} := by
    ext p
    simp only [fiber, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ha, hb⟩, he⟩
      change p.1 - p.2 = hi - lo at he
      have hi' : p.1 ≤ hi := A.le_max' _ ha
      have lo' : lo ≤ p.2 := A.min'_le _ hb
      exact Prod.ext (by linarith only [he, hi', lo']) (by linarith only [he, hi', lo'])
    · rintro rfl
      exact ⟨⟨hhi, hlo⟩, rfl⟩
  rw [he, Finset.card_singleton]

end AtlasMPTQFive

namespace AtlasMPTQFive

open scoped Pointwise

private def HasThreeTermProgression (A : Finset ℝ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a < b ∧ b < c ∧ a + c = b + b

private theorem three_term_of_large_pos_fiber {A : Finset ℝ} (hA : A.card = 5)
    {d : ℝ} (hd : 0 < d) (hcard : 3 ≤ (fiber (A ×ˢ A) pairDiff d).card) :
    HasThreeTermProgression A := by
  classical
  by_contra hno
  let P := fiber (A ×ˢ A) pairDiff d
  let Q := P ×ˢ (Finset.univ : Finset Bool)
  let endpoint (q : (ℝ × ℝ) × Bool) := if q.2 then q.1.1 else q.1.2
  have hf {p : ℝ × ℝ} (hp : p ∈ P) : p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = d := by
    obtain ⟨h, e⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp h
    exact ⟨hx, hy, e⟩
  have h := Finset.card_le_card_of_injOn (s := Q) (t := A) endpoint
    (by
      rintro ⟨p, b⟩ h
      have hp := hf (Finset.mem_product.mp h).1
      cases b
      · simpa [endpoint] using hp.2.1
      · simpa [endpoint] using hp.1)
    (by
      rintro ⟨p, b⟩ hp ⟨q, c⟩ hq he
      obtain ⟨hp₁, hp₂, ep⟩ := hf (Finset.mem_product.mp hp).1
      obtain ⟨hq₁, hq₂, eq⟩ := hf (Finset.mem_product.mp hq).1
      have hp_lt : p.2 < p.1 := by linarith only [ep, hd]
      have hq_lt : q.2 < q.1 := by linarith only [eq, hd]
      cases b <;> cases c <;> simp only [endpoint, Bool.false_eq_true, ↓reduceIte] at he
      · exact Prod.ext (Prod.ext (by linarith only [ep, eq, he]) he) rfl
      · exfalso
        exact hno ⟨q.2, hq₂, p.2, hp₂, p.1, hp₁, by linarith only [he, hq_lt], hp_lt,
          by linarith only [ep, eq, he]⟩
      · exfalso
        exact hno ⟨p.2, hp₂, p.1, hp₁, q.1, hq₁, hp_lt, by linarith only [he, hq_lt],
          by linarith only [ep, eq, he]⟩
      · exact Prod.ext (Prod.ext he (by linarith only [ep, eq, he])) rfl)
  change Q.card ≤ A.card at h
  simp only [Q, Finset.card_product, Finset.card_univ, Fintype.card_bool, hA] at h
  change 3 ≤ P.card at hcard
  omega

private theorem exists_large_fiber_of_card_five {A : Finset ℝ} (hA : A.card = 5)
    (hD : (posDiffs A).card = 5) :
    ∃ d ∈ posDiffs A, 3 ≤ (fiber (A ×ˢ A) pairDiff d).card := by
  classical
  let D := posDiffs A
  let g (d : ℝ) := (fiber (A ×ˢ A) pairDiff d).card
  obtain ⟨d, hd, hg⟩ := exists_posDiff_fiber_card_eq_one hA
  have hcount : ∑ u ∈ D, g u = 10 := sum_posDiff_fibers hA
  by_contra! hno
  have hs : ∑ u ∈ D.erase d, g u ≤ ∑ _u ∈ D.erase d, 2 := by
    refine Finset.sum_le_sum fun u hu ↦ ?_
    exact Nat.le_of_lt_succ (hno u (Finset.mem_of_mem_erase hu))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hd, hD] at hs
  have he := Finset.sum_erase_add D g hd
  change g d = 1 at hg
  rw [hcount, hg] at he
  omega

end AtlasMPTQFive

namespace AtlasMPTQFive

open scoped Pointwise

private theorem card_sum_le_fifteen {A : Finset ℝ} (hA : A.card = 5) :
    (A + A).card ≤ 15 := by
  classical
  let P := A ×ˢ A
  have hsubset : A + A ⊆ (lowerPairs P ∪ equalPairs P).image pairSum := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
    rcases lt_trichotomy b a with h | h | h
    · refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_union_left _ ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, h⟩
    · refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_union_right _ ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, h.symm⟩
    · refine Finset.mem_image.mpr ⟨(b, a), Finset.mem_union_left _ ?_, add_comm b a⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, h⟩
  have h := (Finset.card_le_card hsubset).trans Finset.card_image_le
  refine h.trans ((Finset.card_union_le _ _).trans ?_)
  change (lowerPairs (A ×ˢ A)).card + (equalPairs (A ×ˢ A)).card ≤ 15
  rw [card_lowerPairs_product hA, card_equalPairs_product, hA]

private theorem pos_fiber_sq_bound {A T : Finset ℝ} (hA : A.card = 5)
    (hT : T ⊆ posDiffs A) (hlarge : ∀ d ∈ T, 3 ≤ (fiber (A ×ˢ A) pairDiff d).card) :
    30 + 2 * T.card ≤ (∑ d ∈ posDiffs A, (fiber (A ×ˢ A) pairDiff d).card ^ 2) +
      2 * (posDiffs A).card := by
  classical
  let D := posDiffs A
  let g (d : ℝ) := (fiber (A ×ˢ A) pairDiff d).card
  have hloc (d : ℝ) (hd : d ∈ D) : 3 * g d + (if d ∈ T then 2 else 0) ≤ g d ^ 2 + 2 := by
    by_cases ht : d ∈ T
    · have hh : 3 * g d ≤ g d * g d := Nat.mul_le_mul_right _ (hlarge d ht)
      simpa [ht, pow_two] using Nat.add_le_add_right hh 2
    · simp only [ite_eq_right ht, add_zero]
      have hg : 1 ≤ g d := by
        have hx := (Finset.mem_filter.mp hd).1
        rw [← image_pairDiff] at hx
        obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hx
        exact Finset.one_le_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, he⟩⟩
      by_cases hg₁ : g d = 1
      · simp [hg₁]
      have hg₂ : 2 ≤ g d := by omega
      have h₂ : (2 : ℤ) ≤ (g d : ℤ) := by exact_mod_cast hg₂
      have h₁ : (1 : ℤ) ≤ (g d : ℤ) := by omega
      exact_mod_cast (show (3 : ℤ) * (g d : ℤ) ≤ (g d : ℤ) ^ 2 + 2 by
        nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)])
  have hbon : ∑ d ∈ D, (if d ∈ T then 2 else 0) = 2 * T.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
  have h := Finset.sum_le_sum hloc
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  rw [show ∑ d ∈ D, g d = 10 from sum_posDiff_fibers hA, hbon] at h
  simpa [D, g, Nat.mul_comm] using h

private theorem card_sum_le_card_diff_five (A : Finset ℝ) (hA : A.card = 5) :
    (A + A).card ≤ (A - A).card := by
  classical
  have hnonempty : A.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hSym : ∃ c : ℝ, ∀ a ∈ A, c - a ∈ A
  · obtain ⟨c, hc⟩ := hSym
    exact (card_sum_eq_diff_of_reflection c hc).le
  have h₄ : 4 < (posDiffs A).card := by
    by_contra! h
    exact hSym (reflection_of_posDiffs_card_le_four hA h)
  have hDiff := card_diff_eq_twice_pos_add_one hnonempty
  by_cases hlarge : 7 ≤ (posDiffs A).card
  · exact (card_sum_le_fifteen hA).trans (by omega)
  have he0 := sum_sq_eq_diff_sq A
  change (∑ x ∈ (A ×ˢ A).image pairSum, (fiber (A ×ˢ A) pairSum x).card ^ 2) =
    ∑ d ∈ (A ×ˢ A).image pairDiff, (fiber (A ×ˢ A) pairDiff d).card ^ 2 at he0
  rw [image_pairSum, image_pairDiff, diff_energy_eq A hnonempty, hA] at he0
  change sumEnergy A = 5 ^ 2 + 2 * ∑ d ∈ posDiffs A, (fiber (A ×ˢ A) pairDiff d).card ^ 2
    at he0
  by_cases h₆ : (posDiffs A).card = 6
  · have hupper := sum_energy_upper (T := ∅) hA (Finset.empty_subset _) hSym (by simp)
    have hlower := pos_fiber_sq_bound (T := ∅) hA (Finset.empty_subset _) (by simp)
    simp only [Finset.card_empty, mul_zero, add_zero] at hupper hlower
    omega
  have h₅ : (posDiffs A).card = 5 := by omega
  obtain ⟨d, hd, h3⟩ := exists_large_fiber_of_card_five hA h₅
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, he⟩ :=
    three_term_of_large_pos_fiber hA (Finset.mem_filter.mp hd).2 h3
  let s := b + b
  have hs : s ∈ A + A := Finset.mem_add.mpr ⟨b, hb, b, hb, rfl⟩
  have hlow := pos_fiber_sq_bound (T := {d}) hA
    (Finset.singleton_subset_iff.mpr hd) (by simpa using h3)
  have hhigh := sum_energy_upper (T := {s}) hA (Finset.singleton_subset_iff.mpr hs) hSym (by
    intro t ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · exact ⟨(b, b), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, hb⟩, rfl⟩, rfl⟩⟩
    · exact ⟨(c, a), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, ha⟩, (add_comm c a).trans he⟩,
          hab.trans hbc⟩⟩)
  simp only [Finset.card_singleton, mul_one] at hlow hhigh
  omega

end AtlasMPTQFive

namespace AtlasMPTQFive

open scoped Pointwise

private theorem sumEnergy_add_card_le {A : Finset ℝ}
    (hsmall : ∀ s, (fiber (A ×ˢ A) pairSum s).card ≤ 5) :
    sumEnergy A + 8 * (A + A).card ≤ 6 * A.card ^ 2 + 3 * A.card := by
  classical
  let P := A ×ˢ A
  let r (s : ℝ) := (fiber P pairSum s).card
  let z (s : ℝ) := (equalPairs (fiber P pairSum s)).card
  have hmap (a : ℝ × ℝ) (ha : a ∈ P) : pairSum a ∈ A + A := by
    rw [← image_pairSum]
    exact Finset.mem_image_of_mem pairSum ha
  have hR : ∑ s ∈ A + A, r s = A.card ^ 2 := by
    rw [show ∑ s ∈ A + A, r s = P.card from sum_fiber_card_of_mapsTo P _ pairSum hmap]
    simp [P, Finset.card_product, pow_two]
  have hZ : ∑ s ∈ A + A, z s = A.card := by
    have he (s : ℝ) : equalPairs (fiber P pairSum s) = fiber (equalPairs P) pairSum s :=
      Finset.filter_comm (fun a ↦ pairSum a = s) (fun a ↦ a.1 = a.2) P
    simp only [z, he]
    rw [sum_fiber_card_of_mapsTo (equalPairs P) _ pairSum (fun a ha ↦
      hmap a (Finset.mem_filter.mp ha).1)]
    exact card_equalPairs_product A
  have hlocal (s : ℝ) (hs : s ∈ A + A) : r s ^ 2 + 8 ≤ 6 * r s + 3 * z s := by
    have hr₁ : 1 ≤ r s := by
      rw [← image_pairSum] at hs
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hs
      exact Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, he⟩⟩
    have hr₅ : r s ≤ 5 := hsmall s
    have hz₁ : z s ≤ 1 := card_equal_sum_le_one A s
    have hparity : r s = 2 * (lowerPairs (fiber P pairSum s)).card + z s :=
      sum_fiber_partition A s
    interval_cases hr : r s <;> interval_cases hz : z s <;> norm_num [hr, hz] at * <;> omega
  have h := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  change sumEnergy A + (A + A).card * 8 ≤ 6 * (∑ s ∈ A + A, r s) +
    3 * (∑ s ∈ A + A, z s) at h
  rw [hR, hZ] at h
  simpa only [Nat.mul_comm (A + A).card 8] using h

private theorem square_fiber_bound_two (m : ℕ) :
    5 * m + (if m = 1 then 2 else 0) ≤ m ^ 2 + 6 := by
  by_cases h : m = 1
  · simp [h]
  simp only [ite_eq_right h, add_zero]
  have hd : (m : ℤ) ≤ 2 ∨ 3 ≤ (m : ℤ) := by omega
  suffices 5 * (m : ℤ) ≤ (m : ℤ) ^ 2 + 6 by exact_mod_cast this
  rcases hd with h₂ | h₃
  · nlinarith only [mul_nonneg (show 0 ≤ 2 - (m : ℤ) by omega)
      (show 0 ≤ 3 - (m : ℤ) by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ (m : ℤ) - 2 by omega)
      (show 0 ≤ (m : ℤ) - 3 by omega)]

private theorem square_fiber_bound_three (m : ℕ) :
    7 * m + (if m = 1 then 6 else 0) ≤ m ^ 2 + 12 := by
  by_cases h : m = 1
  · simp [h]
  simp only [ite_eq_right h, add_zero]
  have hd : (m : ℤ) ≤ 3 ∨ 4 ≤ (m : ℤ) := by omega
  suffices 7 * (m : ℤ) ≤ (m : ℤ) ^ 2 + 12 by exact_mod_cast this
  rcases hd with h₃ | h₄
  · nlinarith only [mul_nonneg (show 0 ≤ 3 - (m : ℤ) by omega)
      (show 0 ≤ 4 - (m : ℤ) by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ (m : ℤ) - 3 by omega)
      (show 0 ≤ (m : ℤ) - 4 by omega)]

private theorem sum_square_fiber_bound {α : Type*} (D : Finset α) (m : α → ℕ) (c t b : ℕ)
    (h : ∀ m : ℕ, c * m + (if m = 1 then t else 0) ≤ m ^ 2 + b) :
    c * (∑ d ∈ D, m d) + t * (D.filter fun d ↦ m d = 1).card ≤
      (∑ d ∈ D, m d ^ 2) + b * D.card := by
  have ht : ∑ d ∈ D, (if m d = 1 then t else 0) = t * (D.filter fun d ↦ m d = 1).card := by
    simp [Finset.sum_ite, Nat.mul_comm]
  have hs := Finset.sum_le_sum (s := D) fun d _ ↦ h (m d)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, ht, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id, Nat.mul_comm D.card b] using hs

-- Two singleton positive-difference fibers strengthen the lower bound for the same energy.
private theorem not_sum_dominant_of_small_fibers {A : Finset ℝ} (hA : A.card = 6 ∨ A.card = 7)
    (hsmall : ∀ s, (fiber (A ×ˢ A) pairSum s).card ≤ 5)
    (hunique : 2 ≤ ((posDiffs A).filter (fun d ↦ (fiber (A ×ˢ A) pairDiff d).card = 1)).card) :
    (A + A).card ≤ (A - A).card := by
  classical
  let D := posDiffs A
  let m (d : ℝ) := (fiber (A ×ˢ A) pairDiff d).card
  let U := D.filter (fun d ↦ m d = 1)
  have hU : 2 ≤ U.card := hunique
  have hnonempty : A.Nonempty := Finset.card_pos.mp (by omega)
  have hc : 2 * (∑ d ∈ D, m d) + A.card = A.card * A.card := by
    rw [show (∑ d ∈ D, m d) = (lowerPairs (A ×ˢ A)).card from sum_posDiff_fibers_eq_lowerPairs A]
    have h := card_split_of_swap (A ×ˢ A) (by
      intro p hp
      have hp' := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr ⟨hp'.2, hp'.1⟩)
    rw [Finset.card_product, card_equalPairs_product A] at h
    exact h.symm
  have henergy : sumEnergy A = A.card ^ 2 + 2 * ∑ d ∈ D, m d ^ 2 := by
    have h := sum_sq_eq_diff_sq A
    change (∑ s ∈ (A ×ˢ A).image pairSum, (fiber (A ×ˢ A) pairSum s).card ^ 2) =
      ∑ d ∈ (A ×ˢ A).image pairDiff, (fiber (A ×ˢ A) pairDiff d).card ^ 2 at h
    rw [image_pairSum, image_pairDiff, diff_energy_eq A hnonempty] at h
    exact h
  have hu := sumEnergy_add_card_le hsmall
  have hl₂ := sum_square_fiber_bound D m 5 2 6 square_fiber_bound_two
  have hl₃ := sum_square_fiber_bound D m 7 6 12 square_fiber_bound_three
  change 5 * (∑ d ∈ D, m d) + 2 * U.card ≤ (∑ d ∈ D, m d ^ 2) + 6 * D.card at hl₂
  change 7 * (∑ d ∈ D, m d) + 6 * U.card ≤ (∑ d ∈ D, m d ^ 2) + 12 * D.card at hl₃
  rw [henergy] at hu
  rw [card_diff_eq_twice_pos_add_one hnonempty]
  change (A + A).card ≤ 2 * D.card + 1
  rcases hA with hA | hA <;> norm_num [hA] at hc hu <;> omega

private theorem repeated_of_at_most_one_unique_difference {n : ℕ} (a : Fin (n + 2) → ℝ)
    (ha : StrictMono a)
    (hU : let A := Finset.univ.image a
      ((posDiffs A).filter (fun d ↦ (fiber (A ×ˢ A) pairDiff d).card = 1)).card ≤ 1) :
    ∀ i j, i < j → (i ≠ 0 ∨ j ≠ Fin.last (n + 1)) →
      ∃ u v, u < v ∧ (u ≠ i ∨ v ≠ j) ∧ a j - a i = a v - a u := by
  classical
  let A := Finset.univ.image a
  let last := Fin.last (n + 1)
  let maxDiff := a last - a 0
  let U := (posDiffs A).filter (fun d ↦ (fiber (A ×ˢ A) pairDiff d).card = 1)
  have hU' : U.card ≤ 1 := hU
  have hmem (i : Fin (n + 2)) : a i ∈ A := Finset.mem_image_of_mem a (Finset.mem_univ i)
  have hpos (i j : Fin (n + 2)) (hij : i < j) : a j - a i ∈ posDiffs A :=
    Finset.mem_filter.mpr ⟨Finset.sub_mem_sub (hmem j) (hmem i), sub_pos.mpr (ha hij)⟩
  have hlo (i : Fin (n + 2)) : a 0 ≤ a i := ha.monotone (Fin.zero_le i)
  have hhi (i : Fin (n + 2)) : a i ≤ a last := ha.monotone (Fin.le_last i)
  have hmaxFiber : (fiber (A ×ˢ A) pairDiff maxDiff) = {(a last, a 0)} := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨hm, hdiff⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hm
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h₁
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h₂
      change p.1 - p.2 = a last - a 0 at hdiff
      apply Finset.mem_singleton.mpr
      apply Prod.ext
      · dsimp; linarith only [hdiff, hv, hu, hlo u, hhi v]
      · dsimp; linarith only [hdiff, hv, hu, hlo u, hhi v]
    · intro hp
      obtain rfl := Finset.mem_singleton.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem last, hmem 0⟩, rfl⟩
  have hlast : (0 : Fin (n + 2)) < last := by simp [last, Fin.lt_def]
  have hmax : maxDiff ∈ U := Finset.mem_filter.mpr
    ⟨hpos 0 last hlast, by simp [hmaxFiber]⟩
  intro i j hij hne
  let d := a j - a i
  let P := fiber (A ×ˢ A) pairDiff d
  have hdne : d ≠ maxDiff := by
    intro he
    have hi : a i = a 0 := by dsimp [d, maxDiff] at he; linarith only [he, hlo i, hhi j]
    have hj : a j = a last := by dsimp [d, maxDiff] at he; linarith only [he, hlo i, hhi j]
    exact hne.elim (fun h => h (ha.injective hi)) (fun h => h (ha.injective hj))
  have hdnot : d ∉ U := fun hd => hdne (Finset.card_le_one.mp hU' _ hd _ hmax)
  have hmain : (a j, a i) ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hmem j, hmem i⟩, rfl⟩
  have hcard : 1 < P.card := by
    have hp : 1 ≤ P.card := Finset.one_le_card.mpr ⟨_, hmain⟩
    have hne : P.card ≠ 1 := fun he => hdnot (Finset.mem_filter.mpr ⟨hpos i j hij, he⟩)
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
  have hex : ∃ w ∈ P, w ≠ (a j, a i) := by
    by_cases hp' : p = (a j, a i)
    · exact ⟨q, hq, fun h => hpq (hp'.trans h.symm)⟩
    · exact ⟨p, hp, hp'⟩
  obtain ⟨w, hw, hwne⟩ := hex
  obtain ⟨hmemW, hwDiff⟩ := Finset.mem_filter.mp hw
  obtain ⟨hv, hu⟩ := Finset.mem_product.mp hmemW
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hv
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hu
  have he : a j - a i = a v - a u := by
    change w.1 - w.2 = a j - a i at hwDiff
    rw [hv, hu]
    exact hwDiff.symm
  refine ⟨u, v, ha.lt_iff_lt.mp (sub_pos.mp (he ▸ sub_pos.mpr (ha hij))), ?_, he⟩
  by_contra! h
  exact hwne (Prod.ext (by simpa [h.2] using hv.symm) (by simpa [h.1] using hu.symm))

end AtlasMPTQFive

namespace MetaMathlibExt

open scoped Pointwise

private theorem isMPTQSet_neg_iff {A : Finset ℝ} : IsMPTQSet (-A) ↔ IsMPTQSet A := by
  have hmul : (-A) * (-A) = A * A := by
    change Finset.image₂ (· * ·) (-A) (-A) = Finset.image₂ (· * ·) A A
    simp only [← Finset.image_neg_eq_neg, Finset.image₂_image_left,
      Finset.image₂_image_right, neg_mul_neg]
  have hdiv : (-A) / (-A) = A / A := by
    change Finset.image₂ (· / ·) (-A) (-A) = Finset.image₂ (· / ·) A A
    simp only [← Finset.image_neg_eq_neg, Finset.image₂_image_left,
      Finset.image₂_image_right, neg_div_neg_eq]
  simp only [IsMPTQSet, Finset.mem_neg', neg_zero, hmul, hdiv]

/-- **Logarithmic test for positive MPTQ sets.** Let $A$ be a finite set of positive real
numbers and write $L = \{\log a : a \in A\}$. Then $A$ has more products than quotients if and
only if the difference set $L-L$ has strictly fewer elements than the sumset $L+L$. The
strictly increasing natural logarithm preserves the cardinalities of $A\cdot A$ and $A/A$,
and converts products and quotients into sums and differences.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Theorem 2. -/
public theorem isMPTQSet_iff_card_log_sub_lt_card_log_add {A : Finset ℝ}
    (hpos : ∀ x ∈ A, 0 < x) :
    IsMPTQSet A ↔ ((A.image Real.log) - (A.image Real.log)).card <
      ((A.image Real.log) + (A.image Real.log)).card := by
  let S := A.image Real.log
  have card_log {T : Finset ℝ} (hT : ∀ x ∈ T, 0 < x) : (T.image Real.log).card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    exact Real.log_injOn_pos (hT x hx) (hT y hy) h
  have hadd : (A * A).image Real.log = S + S := by
    change (Finset.image₂ (· * ·) A A).image Real.log =
      Finset.image₂ (· + ·) (A.image Real.log) (A.image Real.log)
    rw [Finset.image_image₂, Finset.image₂_image_left, Finset.image₂_image_right]
    exact Finset.image₂_congr fun a ha b hb => Real.log_mul (hpos a ha).ne' (hpos b hb).ne'
  have hsub : (A / A).image Real.log = S - S := by
    change (Finset.image₂ (· / ·) A A).image Real.log =
      Finset.image₂ (· - ·) (A.image Real.log) (A.image Real.log)
    rw [Finset.image_image₂, Finset.image₂_image_left, Finset.image₂_image_right]
    exact Finset.image₂_congr fun a ha b hb => Real.log_div (hpos a ha).ne' (hpos b hb).ne'
  have hmul := card_log (T := A * A) fun _ hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    exact mul_pos (hpos a ha) (hpos b hb)
  have hdiv := card_log (T := A / A) fun _ hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_div.mp hx
    exact div_pos (hpos a ha) (hpos b hb)
  have hz : 0 ∉ A := fun h => (lt_irrefl 0) (hpos 0 h)
  change IsMPTQSet A ↔ (S - S).card < (S + S).card
  rw [← hadd, ← hsub, hmul, hdiv]
  simp [IsMPTQSet, hz]

private theorem not_isMPTQSet_of_card_five_pos_from_comparison
    (additiveFive : ∀ S : Finset ℝ, S.card = 5 → (S + S).card ≤ (S - S).card)
    {A : Finset ℝ} (hcard : A.card = 5) (hpos : ∀ x ∈ A, 0 < x) : ¬ IsMPTQSet A := by
  have hLog : (A.image Real.log).card = A.card :=
    Finset.card_image_of_injOn fun x hx y hy h => Real.log_injOn_pos (hpos x hx) (hpos y hy) h
  exact fun h => (not_lt_of_ge (additiveFive _ (hLog.trans hcard)))
    ((isMPTQSet_iff_card_log_sub_lt_card_log_add hpos).mp h)

private theorem not_isMPTQSet_of_card_eq_five_from_comparison
    (additiveFive : ∀ S : Finset ℝ, S.card = 5 → (S + S).card ≤ (S - S).card)
    {A : Finset ℝ} (hcard : A.card = 5) : ¬ MetaMathlibExt.IsMPTQSet A := by
  by_cases hzero : (0 : ℝ) ∈ A
  · exact not_isMPTQSet_of_zero_mem hzero
  have smallCase {B : Finset ℝ} (hcardB : B.card = 5) (hz : (0 : ℝ) ∉ B)
      (hn : (B.filter (· < 0)).card ≤ 2) : ¬ IsMPTQSet B := by
    obtain h | h | h : (B.filter (· < 0)).card = 0 ∨ (B.filter (· < 0)).card = 1 ∨
        (B.filter (· < 0)).card = 2 := by omega
    · apply not_isMPTQSet_of_card_five_pos_from_comparison additiveFive hcardB
      intro x hx
      refine lt_of_le_of_ne (le_of_not_gt ?_) (ne_of_mem_of_not_mem hx hz).symm
      intro hxneg
      have hx' : x ∈ B.filter (· < 0) := Finset.mem_filter.mpr ⟨hx, hxneg⟩
      rw [Finset.card_eq_zero.mp h] at hx'
      exact Finset.notMem_empty x hx'
    · exact not_isMPTQSet_of_card_five_one_neg hcardB h
    · exact not_isMPTQSet_of_card_five_two_neg hcardB h
  by_cases hsmall : (A.filter (· < 0)).card ≤ 2
  · exact smallCase hcard hzero hsmall
  -- With zero absent, negation carries the complement of the negative part to the negative part.
  have hfilter : (-A).filter (· < 0) = -(A.filter (fun x => ¬ x < 0)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_neg']
    refine and_congr_right fun hx => ⟨fun h => (neg_pos.mpr h).not_gt, fun h => ?_⟩
    exact neg_pos.mp (lt_of_le_of_ne (le_of_not_gt h) (ne_of_mem_of_not_mem hx hzero).symm)
  have hsmallNeg : ((-A).filter (· < 0)).card ≤ 2 := by
    rw [hfilter, Finset.card_neg]
    have hc := Finset.card_filter_add_card_filter_not (s := A) (p := (· < 0))
    omega
  have hzNeg : (0 : ℝ) ∉ -A := by simpa only [Finset.mem_neg', neg_zero] using hzero
  have hcardNeg : (-A).card = 5 := (Finset.card_neg A).trans hcard
  exact fun hM => smallCase hcardNeg hzNeg hsmallNeg (isMPTQSet_neg_iff.mpr hM)

/-- **No MPTQ set has five elements.** No set of five real numbers is an MPTQ set.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Theorem 3 (`integers-2024-A96-thm-3`). -/
public theorem not_isMPTQSet_of_card_eq_five {A : Finset ℝ} (hcard : A.card = 5) :
    ¬ IsMPTQSet A :=
  not_isMPTQSet_of_card_eq_five_from_comparison
    AtlasMPTQFive.card_sum_le_card_diff_five hcard

end MetaMathlibExt
