/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic

/-! # Opposite effects of a wealth transfer under two contribution ceilings -/

@[expose] public section
namespace MathlibExt.GameTheory.CappedGivingTransfer

/-- **Utility from keeping private wealth and supplying a public good.** With initial
wealth $w$, an own contribution $z$ leaves $w-z$ for private consumption. Total public
provision is $z+y$, including the other donor's gift. Utility is the product of retained
wealth and provision. A gift must be nonnegative, must not exceed wealth, and must not
exceed the common contribution ceiling. The two wealth levels always sum to one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, describes pure Nash
incentives. The two-donor utility and capped budgets are defined here. -/
def utility (w z y : ℝ) := (w - z) * (z + y)

/-- **Redistributing the same wealth increases giving at one ceiling and reduces it at another.**
Let $x$ be the smaller endowment. For $h<x<3h$, $x<1/3$, and $2H>1-x$, the low ceiling
$h$ binds only the richer donor; the poorer supplies $(x-h)/2$. At the higher ceiling
$H$ only the richer gives, supplying $(1-x)/2$. These are the unique pure equilibria
against all feasible real gifts. Transferring more wealth to the poorer donor inside
this region therefore *raises* total provision at the lower ceiling and *lowers* it
at the higher ceiling, despite identical endowments and tastes in the two comparisons.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The reversal between the two ceilings is derived here. -/
theorem flip (h H : ℝ) (fee : 0 < h) :
    let region := fun x : ℝ => h<x ∧ x<3 * h ∧ x<1 / 3 ∧ 1 - x<2 * H
    let best := fun c w z y => z ∈ Set.Icc 0 (min w c) ∧
      ∀ t ∈ Set.Icc 0 (min w c), utility w t y ≤ utility w z y
    let eq := fun c x z y => best c (1 - x) z y ∧ best c x y z
    (∀ x, region x → ∀ z y, (eq h x z y ↔ z=h ∧ y=(x - h) / 2) ∧
      (eq H x z y ↔ z=(1 - x) / 2 ∧ y=0)) ∧
      ∀ x u, region x → region u → x<u → ∀ z y Z Y p q P Q,
        eq h x z y → eq h u Z Y → eq H x p q → eq H u P Q → z + y<Z + Y ∧ P + Q<p + q := by
  intro region best eq
  have reply c w z y (cp : 0<c) (wp : 0<w) (yn : 0≤y) :
      best c w z y ↔ z=max 0 (min c ((w - y) / 2)) := by
    let a := max 0 (min c ((w - y) / 2)); have bound : a ∈ Set.Icc 0 (min w c) := by
      dsimp [a]; constructor <;> grind
    have win t (box : t ∈ Set.Icc 0 (min w c)) (ne : t≠a) : utility w t y < utility w a y := by
      have id : utility w a y - utility w t y=(a - t) * (w - y - a - t) := by dsimp [utility]; ring
      rcases lt_or_gt_of_ne ne with l|l
      · have e : a≤(w - y) / 2 := by dsimp [a] at l ⊢; grind [box.1]
        nlinarith only [id, mul_pos (sub_pos.mpr l) (show 0<w - y - a - t by linarith only [e, l])]
      · have e : (w - y) / 2≤a := by dsimp [a] at l ⊢; grind [box.2]
        nlinarith only [id, mul_pos (sub_pos.mpr l)
          (show 0<t + a - (w - y) by linarith only [e, l])]
    constructor
    · intro b; by_contra ne; exact (win _ b.1 ne).not_ge (b.2 _ bound)
    · intro e; change z=a at e; subst z; exact ⟨bound, fun t box =>
        (eq_or_ne t a).elim (fun v => v ▸ le_rfl) (fun v => (win _ box v).le)⟩
  have rules x (hx : region x) z y : (eq h x z y ↔ z=h ∧ y=(x - h) / 2) ∧
      (eq H x z y ↔ z=(1 - x) / 2 ∧ y=0) := by
    obtain ⟨hx, x3, third, top⟩ := hx; have xp := fee.trans hx
    have rich : 0<1 - x := by linarith only [third]
    have Hp : 0<H := by linarith only [rich, top]
    have fixed c (cp : 0<c) : eq c x z y ↔ z=max 0 (min c ((1 - x - y) / 2)) ∧
        y=max 0 (min c ((x - z) / 2)) := by
      constructor
      · rintro ⟨a, b⟩; exact ⟨(reply _ _ _ _ cp rich b.1.1).1 a, (reply _ _ _ _ cp xp a.1.1).1 b⟩
      · intro b; have zn : 0≤z := b.1 ▸ le_max_left ..; have yn : 0≤y := b.2 ▸ le_max_left ..
        exact ⟨(reply _ _ _ _ cp rich yn).2 b.1, (reply _ _ _ _ cp xp zn).2 b.2⟩
    let F := fun c w y : ℝ => max 0 (min c ((w - y) / 2))
    have lip c w y t : 2*|F c w y - F c w t|≤|y - t| := by
      let m := fun v : ℝ => min c ((w - v) / 2)
      have a : |F c w y - F c w t|≤|m y - m t| := by
        change |max 0 (m y) - max 0 (m t)|≤|m y - m t|
        rw [max_comm 0 (m y), max_comm 0 (m t)]
        exact abs_max_sub_max_le_abs (m y) (m t) 0
      have b := abs_min_sub_min_le_max c ((w - y) / 2) c ((w - t) / 2)
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at b
      have e : (w - y) / 2 - (w - t) / 2=(t - y) / 2 := by ring
      rw [e, abs_div, abs_sub_comm t y, abs_of_pos (by norm_num : (0 : ℝ)<2)] at b
      linarith only [a.trans b]
    have unique c u v (A : u=F c (1 - x) v) (B : v=F c x u) :
        (z=F c (1 - x) y ∧ y=F c x z) ↔ z=u ∧ y=v := by
      constructor
      · rintro ⟨a, b⟩; have L := lip c (1 - x) y v; have R := lip c x z u
        rw [← a,← A] at L; rw [← b,← B] at R
        have one : |z - u|=0 := by linarith only [L, R, abs_nonneg (z - u)]
        have two : |y - v|=0 := by linarith only [L, R, abs_nonneg (y - v)]
        exact ⟨sub_eq_zero.mp (abs_eq_zero.mp one), sub_eq_zero.mp (abs_eq_zero.mp two)⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨A, B⟩
    rw [fixed _ fee, fixed _ Hp]; constructor
    · apply unique <;> dsimp [F] <;> grind
    · apply unique <;> dsimp [F] <;> grind
  refine ⟨rules, ?_⟩; intro x u rx ru l z y Z Y p q P Q a b c d
  obtain ⟨rfl, rfl⟩ := (rules _ rx _ _).1.1 a; obtain ⟨rfl, rfl⟩ := (rules _ ru _ _).1.1 b
  obtain ⟨rfl, rfl⟩ := (rules _ rx _ _).2.1 c; obtain ⟨rfl, rfl⟩ := (rules _ ru _ _).2.1 d
  constructor <;> linarith

end MathlibExt.GameTheory.CappedGivingTransfer
