/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Equilibrium rents and receipts in the public-value all-pay auction -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AsymmetricAllPay
open MeasureTheory Set

/-- **Winning probability against a uniform bid with an atom at zero.** A bidder has to
pay its bid regardless of who wins. Its opponent bids zero with probability $z$, and
otherwise draws uniformly from the interval from zero to $L>0$. A nonnegative bid $x$
wins the zero atom for sure if positive and with probability $t$ if zero. Against the
continuous component, the winning probability is the length of the part of $(0,L)$ below
$x$, divided by $L$. Ties there have probability zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §14.4.3, p. 241, specifies the all-pay rule.
The win function for a mixed opponent bid is defined here. -/
def win (L z t x : ℝ) := z * (if 0 < x then 1 else t)+
  (1 - z) * (volume.real (Ioo 0 (min x L)) / L)

/-- **Public unequal values: rents, all best bids, and seller revenue.** Two bidders value
one item at $H≥L>0$. The bidder with value $H$ bids uniformly on $(0,L)$; the bidder with
value $L$ bids zero with probability $z=1-L/H$ and otherwise uses that same uniform law.
Bids are independent and nonnegative, and ties at zero favor the first bidder with any
fixed probability $t$ in $[0,1]$. The resulting equilibrium rents are $H-L$ and zero.
Every first-bidder bid in $(0,L]$ is optimal; zero is also optimal exactly when $H=L$ or
$t=1$. The weaker bidder's optimal bids are precisely $[0,L]$. Expected total payments
are $L/2+L^2/(2H)$, including the equal-value case.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §14.4.3, p. 241, describes all-pay auctions.
The complete-information bid laws, best responses, and receipts are proved here. -/
theorem equilibrium (H L t : ℝ) (pos : 0 < L) (le : L ≤ H) (tie : t ∈ Icc 0 1) :
    let z := 1 - L / H; let strong := fun x => H * win L z t x - x
    let weak := fun x => L * win L 0 (1 - t) x - x
    z ∈ Icc (0 : ℝ) 1 ∧ (∀ x ≥ 0, strong x ≤ H - L ∧
      (strong x=H - L ↔ x ≤ L ∧ (0 < x ∨ H=L ∨ t=1))) ∧
      (∀ x ≥ 0, weak x ≤ 0 ∧ (weak x=0 ↔ x ≤ L)) ∧
      ((1 + (1 - z)) / L) * (∫ x in (0 : ℝ)..L, x)=L / 2 + L ^ 2 / (2 * H) := by
  intro z strong weak; have hp := pos.trans_le le
  have z0 : 0 ≤ z := sub_nonneg.mpr ((div_le_one hp).2 le)
  have z1 : z ≤ 1 := sub_le_self _ (div_nonneg pos.le hp.le)
  have form x (hx : 0 ≤ x) : volume.real (Ioo 0 (min x L))=min x L := by
    rw [Real.volume_real_Ioo, sub_zero, max_eq_left (le_min hx pos.le)]
  refine ⟨⟨z0, z1⟩, ?_, ?_, ?_⟩
  · intro x hx; change H * (z * _ + (1 - z) * _) - x ≤ _ ∧ _
    by_cases px : 0 < x
    · have e : strong x=H - L + min x L - x := by
        dsimp only [strong, win]; rw [form x hx]; simp only [px, ite_true]
        dsimp [z]; field_simp; ring
      change strong x ≤ H - L ∧ _; rw [e]; constructor
      · linarith [min_le_left x L]
      · simp only [px, true_or, and_true]; constructor
        · intro a; linarith [min_le_right x L]
        · intro a; rw [min_eq_left a]; ring
    · have ex : x=0 := le_antisymm (le_of_not_gt px) hx; subst x
      have e : strong 0=(H - L) * t := by
        dsimp [strong, win, z]; rw [form 0 le_rfl, min_eq_left pos.le]; simp; field_simp
      change strong 0 ≤ H - L ∧ _; rw [e]; constructor
      · simpa using mul_le_mul_of_nonneg_left tie.2 (sub_nonneg.mpr le)
      · simp only [pos.le, not_lt.mpr le_rfl, false_or, true_and]
        constructor
        · intro eq; have zero : (H - L) * (t - 1)=0 := by linarith
          rcases mul_eq_zero.mp zero with h | h <;> first | exact Or.inl (sub_eq_zero.mp h) |
            exact Or.inr (sub_eq_zero.mp h)
        · rintro (rfl|rfl) <;> ring
  · intro x hx; have e : weak x=min x L - x := by
      dsimp [weak, win]; rw [form x hx]; field_simp; ring
    rw [e]; constructor
    · linarith [min_le_left x L]
    · rw [sub_eq_zero, min_eq_left_iff]
  · dsimp [z]; rw [integral_id]; field_simp; ring

end MathlibExt.GameTheory.AsymmetricAllPay
