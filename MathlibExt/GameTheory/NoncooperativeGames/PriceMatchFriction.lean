/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A claim-cost cliff in pure price competition -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PriceMatchFriction

/-- **Cash receipts of a shop that promises to match its rival.** Each shop starts with
one unit of customers. They can pay their home quote, obtain the rival quote at home by
incurring hassle $h$, or visit the rival at switching cost $s$. Equal all-in costs favor
staying, and at home customers avoid a claim if indifferent. Each customer buys one
unit; shops have zero marginal cost. A customer who claims pays the shop the rival's
quote, not that quote plus the hassle. Both shops must post in the same closed price interval.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, describes individual
action changes. The two shops, tie choices and price match are specified here. -/
def cash (s h x y : ℝ) :=
  (if s<h ∧ y + s<x then 0 else if y + h<x then y else x)+
    (if s<h ∧ x + s<y then x else 0)

/-- **Price-matching competition has either a unique ceiling equilibrium or no pure one.**
Suppose quotes lie between zero and $V>0$, and both the switching cost $s$ and the
claim hassle $h$ are positive. For a pure equilibrium both shops must post $V$. This
works exactly when $h≤s$ or $V≤2s$. Hence if $V>2s$, the price ceiling is sustained at
$h=s$ but every arbitrarily small increase above $s$ eliminates *all* pure equilibria.
The cutoff accounts for deviations by either shop to any real quote in the interval.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns pure Nash
incentives. The sharp friction discontinuity is proved here. -/
theorem ceiling (V s h : ℝ) (cap : 0 < V) (sw : 0 < s) (hassle : 0 < h) :
    let I := Set.Icc (0 : ℝ) V
    let best := fun x y => x ∈ I ∧ ∀ z ∈ I, cash s h z y ≤ cash s h x y
    ∀ x y, (best x y ∧ best y x) ↔ x=V ∧ y=V ∧ (h≤s ∨ V≤2 * s) := by
  intro I best
  have same x : cash s h x x=x := by dsimp [cash]; split_ifs <;> grind
  have under x y (gap : x<y) (ix : x ∈ I) (iy : y ∈ I) : ¬best x y := by
    intro b; by_cases both : s<h ∧ x + s<y
    · let z := (x + y - s) / 2
      have up : x<z := by dsimp [z]; linarith only [both.2]
      have space : z + s<y := by dsimp [z]; linarith only [both.2]
      have iz : z ∈ I := ⟨ix.1.trans up.le, by linarith only [space, iy.2, sw]⟩
      have v := b.2 _ iz; dsimp [cash] at v; split_ifs at v <;> grind
    · have v := b.2 _ iy; rw [same] at v; dsimp [cash] at v; split_ifs at v <;> grind
  have common x (b : best x x) : x=V := by
    rcases lt_or_eq_of_le b.1.2 with lt|eq
    · let t := min s (min h (V - x)) / 2
      have pos : 0<t := by dsimp [t]; positivity [sub_pos.mpr lt]
      have one : 2 * t≤s := by dsimp [t]; linarith only [min_le_left s (min h (V - x))]
      have small : 2 * t≤min h (V - x) := by
        dsimp [t]; linarith only [min_le_right s (min h (V - x))]
      have two := small.trans (min_le_left ..); have three := small.trans (min_le_right ..)
      have z := b.2 (x + t) ⟨by linarith only [b.1.1, pos], by linarith only [three, pos]⟩
      rw [same] at z; dsimp [cash] at z; split_ifs at z <;> grind
    · exact eq
  have holds : best V V ↔ h≤s ∨ V≤2 * s := by
    constructor
    · intro b; by_contra! no
      let z := (V / 2 + (V - s)) / 2
      have above : V / 2<z := by dsimp [z]; linarith only [no.2]
      have below : z + s<V := by dsimp [z]; linarith only [no.2]
      have dev := b.2 z ⟨by linarith only [above, cap], by linarith only [below, sw]⟩
      rw [same] at dev; dsimp [cash] at dev; split_ifs at dev <;> grind
    · intro good; refine ⟨⟨cap.le, le_rfl⟩, ?_⟩; intro z iz
      rw [same]; dsimp [cash]; split_ifs <;> grind [iz.2]
  intro x y; constructor
  · rintro ⟨bx, byy⟩; have eq : x=y := by
      rcases lt_trichotomy x y with l|eq|l
      · exact (under _ _ l bx.1 byy.1 bx).elim
      · exact eq
      · exact (under _ _ l byy.1 bx.1 byy).elim
    subst y; have hit := common _ bx; subst x; exact ⟨rfl, rfl, holds.1 bx⟩
  · rintro ⟨rfl, rfl, hv⟩; exact ⟨holds.2 hv, holds.2 hv⟩

end MathlibExt.GameTheory.PriceMatchFriction
