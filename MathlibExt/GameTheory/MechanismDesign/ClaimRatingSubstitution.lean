/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Optional claim reporting can reward a costlier loss mix -/

@[expose] public section
namespace MathlibExt.GameTheory.ClaimRatingSubstitution

/-- **Expected uninsured payment after the customer chooses whether to file.** Small
and large losses $L,H$ occur separately with probabilities $a,b$; otherwise damage is
zero. Filing fully reimburses a loss but triggers surcharge $s$. Paying privately avoids
the surcharge, so each loss leaves the cheaper of the two amounts with the customer.
The customer is risk neutral. Surcharges are transfers, not destroyed resources.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares choices
by payoff. The claim filing and payment alternatives are defined here. -/
def bill (L H a b s : ℝ) := a * min L s + b * min H s

/-- **Only an intermediate surcharge rewards a mean-preserving, costly shift.** Suppose
$0<L<H$, $t,c>0$, $a≥tH$, $b≥0$, and $a+b≤1$. Spending effort cost $c$ removes $tH$
from the small-loss probability and adds $tL$ to the large-loss probability. The new
law is feasible and has fewer loss events but identical expected physical damage, so
total resource cost strictly rises. For a nonnegative surcharge $s$, the customer
strictly prefers the change exactly for $c/(t(H-L))<s<H-c/(tL)$. This open band exists
exactly when $c<tL(H-L)$. At the endpoints equality gives no strict preference; free
claims and a surcharge at least the maximum loss never induce the change.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, tests deviations.
The interior incentive window and the resource-cost comparison are proved here. -/
theorem band (L H t c a b : ℝ) (small : 0 < L) (ordered : L < H) (shift : 0 < t)
    (cost : 0 < c) (enough : t * H ≤ a) (bn : 0 ≤ b) (mass : a + b ≤ 1) :
    let x := a - t * H; let y := b + t * L; let D := t * (H - L); let K := t * L
    let change := fun s => c + bill L H x y s < bill L H a b s
    0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ x + y<a + b ∧ x * L + y * H=a * L + b * H ∧
      a * L + b * H<c + x * L + y * H ∧
      (∀ s≥0, change s ↔ s ∈ Set.Ioo (c / D) (H - c / K)) ∧
      ((∃ s≥0, change s) ↔ c<K * (H - L)) ∧ ¬change 0 ∧ ∀ s≥H,¬change s := by
  intro x y D K change
  have dp : 0<D := mul_pos shift (sub_pos.mpr ordered)
  have kp : 0<K := mul_pos shift small
  have fewer : x + y<a + b := by dsimp [x, y]; nlinarith only [dp]
  have physical : x * L + y * H=a * L + b * H := by dsimp [x, y]; ring
  have law s (sn : 0≤s) : change s ↔ s ∈ Set.Ioo (c / D) (H - c / K) := by
    rw [Set.mem_Ioo, div_lt_iff₀ dp,
      show s<H - c / K ↔ c / K<H - s by constructor <;> intro h <;> linarith,
      div_lt_iff₀ kp]; dsimp [change, bill, x, y, D, K]
    rcases le_total s L with l|l
    · rw [min_eq_right l, min_eq_right (l.trans ordered.le)]
      constructor
      · intro e; constructor <;> nlinarith only [e, mul_nonneg (mul_nonneg shift.le
          (small.trans ordered).le) (sub_nonneg.mpr l)]
      · rintro ⟨e, _⟩; linarith only [e]
    · rw [min_eq_left l]; rcases le_total s H with r|r
      · rw [min_eq_right r]; constructor
        · intro e; constructor <;> nlinarith only [e, mul_nonneg (mul_nonneg shift.le
            (small.trans ordered).le) (sub_nonneg.mpr l)]
        · rintro ⟨_, e⟩; linarith only [e]
      · rw [min_eq_left r]; constructor
        · intro e; exfalso; linarith only [e, cost]
        · rintro ⟨_, e⟩; exfalso
          nlinarith only [e, cost, mul_nonneg kp.le (sub_nonneg.mpr r)]
  have peak : change L ↔ c<K * (H - L) := by
    dsimp [change, bill, x, y, K]; rw [min_self, min_eq_right ordered.le]; constructor <;>
      intro e <;> linarith only [e]
  refine ⟨sub_nonneg.mpr enough, add_nonneg bn kp.le, fewer.le.trans mass, fewer, physical,
    by linarith only [cost, physical], law, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨s, sn, ok⟩; obtain ⟨lo, hi⟩ := (law s sn).1 ok
      rcases le_total s L with le|le
      · have h := (div_lt_iff₀ dp).1 lo
        have m := mul_le_mul_of_nonneg_right le dp.le; dsimp [D, K] at *; linarith only [h, m]
      · have h := (div_lt_iff₀ kp).1 (show c / K<H - s by linarith only [hi])
        have m := mul_le_mul_of_nonneg_right le kp.le; dsimp [K] at *; linarith only [h, m]
    · intro h; exact ⟨L, small.le, peak.2 h⟩
  · intro bad; have h := ((law 0 le_rfl).1 bad).1; exact (div_pos cost dp).not_gt h
  · intro s le bad; have h := ((law s ((small.trans ordered).le.trans le)).1 bad).2
    linarith only [le, h, div_pos cost kp]

end MathlibExt.GameTheory.ClaimRatingSubstitution
