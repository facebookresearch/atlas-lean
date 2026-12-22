/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# A cycle potential for transpositions with additive item prices

A cycle of size `k` has two candidate bills. In both we pay its sum of weights. The
remaining term is either `(k−2)m`, using its lightest item internally, or `m+(k+1)g`,
using a globally cheapest item. Signed arithmetic makes the formula valid for a fixed
point: its correction is the negative of its sole weight, so its bill is zero.
-/

@[expose] public section
namespace Equiv.Perm.ItemCost
open _root_.Finset

/-- **Adjustment to the sum of weights in a nonempty cycle.** Here `k` is its length,
`a` its minimum weight and `g` the global minimum. Integer arithmetic avoids truncating
the internal adjustment for singleton cycles.

Source: potential for the additive item-swap objective developed here. -/
def adjust (g k a : ℤ) := min ((k-2)*a) (a+(k+1)*g)

/-- **A cycle merger changes the adjustment by at most the two cycle minima.** This
holds in both directions, so the same estimate pays for a split. It does not require
the merge to be one of the swaps in an optimal construction.

Source: two-strategy potential inequality proved here. -/
theorem adjust_splice {g a b k l : ℤ} (ga : g ≤ a) (gb : g ≤ b) (ng : 0 ≤ g)
    (hk : 1 ≤ k) (hl : 1 ≤ l) :
    let diff := adjust g (k+l) (min a b) - adjust g k a - adjust g l b;
    -(a+b) ≤ diff ∧ diff ≤ a+b := by
  suffices aux : ∀ (a b k l : ℤ), g ≤ a → a ≤ b → 1 ≤ k → 1 ≤ l →
      -(a+b) ≤ adjust g (k+l) a - adjust g k a - adjust g l b ∧
        adjust g (k+l) a - adjust g k a - adjust g l b ≤ a+b by
    rcases le_total a b with ab|ba
    · simpa [min_eq_left ab] using aux a b k l ga ab hk hl
    · have h := aux b a l k gb ba hl hk; dsimp only; rw [min_eq_right ba,add_comm k l]; omega
  intro a b k l ga ab hk hl
  have la := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ab)
  have lg := mul_nonneg (by omega : 0 ≤ l) (sub_nonneg.mpr ga)
  have kg := mul_nonneg (by omega : 0 ≤ k) (sub_nonneg.mpr ga)
  have lb := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (ga.trans ab))
  unfold adjust; constructor
  · apply le_sub_iff_add_le.mpr; apply le_sub_iff_add_le.mpr; apply le_min
    · nlinarith [min_le_right ((l-2)*b) (b+(l+1)*g),min_le_left ((k-2)*a) (a+(k+1)*g)]
    · nlinarith [min_le_right ((l-2)*b) (b+(l+1)*g),min_le_right ((k-2)*a) (a+(k+1)*g)]
  · have int := min_le_left ((k+l-2)*a) (a+(k+l+1)*g)
    have ext := min_le_right ((k+l-2)*a) (a+(k+l+1)*g)
    rcases le_total ((k-2)*a) (a+(k+1)*g) with ik|ek
    · rw [min_eq_left ik]; rcases le_total ((l-2)*b) (b+(l+1)*g) with il|el
      · rw [min_eq_left il]; nlinarith
      · rw [min_eq_right el]; nlinarith
    · rw [min_eq_right ek]; rcases le_total ((l-2)*b) (b+(l+1)*g) with il|el
      · rw [min_eq_left il]; nlinarith
      · rw [min_eq_right el]; nlinarith

variable {α : Type*}

/-- **Minimum item weight of a block**, zero only as a default on the unused empty block.

Source: finite minimum used here. -/
def light (w : α → ℕ) (C : Finset α) : ℕ :=
  if h : C.Nonempty then (C.image w).min' (h.image w) else 0

/-- **The minimum in a nonempty block is attained and lower-bounds all its weights.**

Source: finset minimum applied to the image of the weight map. -/
theorem light_spec (w : α → ℕ) {C : Finset α} (hc : C.Nonempty) :
    (∃ x ∈ C, w x = light w C) ∧ ∀ x ∈ C, light w C ≤ w x := by
  rw [light,dite_eq_left hc]
  exact ⟨mem_image.mp (min'_mem ..),fun _ hx => min'_le _ _ (mem_image_of_mem _ hx)⟩

/-- **Cycle contribution to the sorting potential.** Pay its mass plus the smaller
of the two pivot adjustments; each singleton contributes zero.

Source: additive-price sorting potential defined here. -/
def block (w : α → ℕ) (g : ℕ) (C : Finset α) : ℤ :=
  (∑ x ∈ C, (w x : ℤ)) + adjust g C.card (light w C)

/-- **Fixed items need not be charged.** This includes zero-weight items.

Source: singleton specialization of the potential. -/
theorem block_singleton (w : α → ℕ) (g : ℕ) (x : α) : block w g {x} = 0 := by
  simp [block,light,adjust]; omega

/-- **Joining two disjoint nonempty blocks costs at most the weights of the selected
items, and splitting them costs at most the same.** This inequality is independent of
how the items are ordered inside their cycles.

Source: the adjustment inequality and finite additivity of mass proved here. -/
theorem block_splice [DecidableEq α] {w : α → ℕ} {g : ℕ} (global : ∀ x, g ≤ w x)
    {A B : Finset α} (dis : Disjoint A B)
    {x y} (hx : x ∈ A) (hy : y ∈ B) :
    let diff := block w g (A ∪ B) - block w g A - block w g B;
    -((w x : ℤ)+w y) ≤ diff ∧ diff ≤ (w x : ℤ)+w y := by
  obtain ⟨⟨a,ma,ea⟩,loA⟩ := light_spec w ⟨_,hx⟩; obtain ⟨⟨b,mb,eb⟩,loB⟩ := light_spec w ⟨_,hy⟩
  obtain ⟨⟨u,mu,eu⟩,lo⟩ := light_spec w (show (A ∪ B).Nonempty from ⟨x,mem_union_left _ hx⟩)
  have eq : light w (A ∪ B) = min (light w A) (light w B) := by
    apply le_antisymm (le_min (ea ▸ lo _ (mem_union_left B ma)) (eb ▸ lo _ (mem_union_right A mb)))
    rw [← eu]; rcases mem_union.mp mu with m|m
    · exact (min_le_left ..).trans (loA _ m)
    · exact (min_le_right ..).trans (loB _ m)
  have ga := global a; have gb := global b; rw [ea] at ga; rw [eb] at gb
  have ha := loA x hx; have hb := loB y hy
  have bound := adjust_splice (a := (light w A : ℤ)) (b := (light w B : ℤ))
    (by exact_mod_cast ga) (by exact_mod_cast gb) (Int.natCast_nonneg g)
    (by exact_mod_cast card_pos.mpr ⟨x,hx⟩ : 1 ≤ (A.card : ℤ))
    (by exact_mod_cast card_pos.mpr ⟨y,hy⟩ : 1 ≤ (B.card : ℤ))
  simp only [block,sum_union dis,card_union_of_disjoint dis,eq,Nat.cast_add,Nat.cast_min]
  dsimp only at bound
  omega

end Equiv.Perm.ItemCost
