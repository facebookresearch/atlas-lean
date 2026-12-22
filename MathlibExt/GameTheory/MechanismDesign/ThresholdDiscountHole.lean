/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Designing the hole in demand created by an all-units discount -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ThresholdDiscountHole

/-- **Utility from ordering with an all-units discount.** The nonnegative real order
$x$ is charged the regular price $p$ per unit below the positive threshold $H$, and
the lower rate $r$ on *every* unit at and above $H$. A buyer with intercept $v$ has
benefit $vx-x^2/2$ before the bill. The posted tariff is common to all buyers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns comparing
available choices. The discontinuous billing schedule and order quantities are defined here. -/
def utility (H p r v x : ℝ) := v * x - x ^ 2 / 2 - (if x<H then p * x else r * x)

/-- **An order hole and the end of bunching pin down a common discount schedule.**
For any real numbers $0<L<H<B$, prescribe $L$ as the last regular order at the jump,
$H$ as the quantity threshold and $B$ as the final buyer intercept ordering exactly
$H$. The discounted rate is $B-H$; the regular rate exceeds it by $(H-L)^2/(2H)$.
For every intercept from the regular rate through that rate plus $H$, classify all
optimal nonnegative orders. At the switch both $L$ and $H$, and nothing between, are
optimal. Above it the threshold holds up to $B$, then usage grows again. Any other
regular and discounted rates exhibiting the same end of bunching ($r+H=B$) and the
tie between $L$ and $H$ at the regular marginal intercept $p+L$ coincide with these.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the incentive
comparison. The gap, bunching interval and inverse tariff are derived here. -/
theorem design (L H B : ℝ) (range : 0 < L ∧ L < H ∧ H < B) :
    let r := B - H; let p := r + (H - L) ^ 2 / (2 * H); let T := p + L
    let best := fun a b v x => 0≤x ∧ ∀ y≥0, utility H a b v y≤utility H a b v x
    0<r ∧ r<p ∧ T<B ∧ (∀ v ∈ Set.Icc p (p + H),∀ x, best p r v x ↔
      (v≤T ∧ x=v - p) ∨ (T≤v ∧ x=max H (v - r))) ∧
      ∀ a b : ℝ, b + H=B → best a b (a + L) L → best a b (a + L) H → a=p ∧ b=r := by
  intro r p T best; have hp := range.1.trans range.2.1; have rp := sub_pos.mpr range.2.2
  have den : 0<2 * H := by linarith
  have eq : (p - r) * (2 * H)=(H - L) ^ 2 := by
    dsimp [p]; rw [add_sub_cancel_left, div_mul_cancel₀ _ den.ne']
  have disc : r<p := by
    dsimp [p]; linarith only [div_pos (sq_pos_of_pos (sub_pos.mpr range.2.1)) den]
  have tb : T<B := by
    dsimp [T, r] at *; by_contra! no
    nlinarith only [eq, mul_le_mul_of_nonneg_right no den.le,
      mul_pos (sub_pos.mpr range.2.1) (add_pos hp range.1)]
  refine ⟨rp, disc, tb, ?_, ?_⟩
  · intro v hv x; let u := v - p; let z := max H (v - r)
    have un : 0≤u := sub_nonneg.mpr hv.1; have uh : u≤H := by dsimp [u]; linarith only [hv.2]
    have hz : H≤z := le_max_left ..; have zn := hp.le.trans hz
    let S := u ^ 2 / 2; let V := utility H p r v z
    have low y (yH : y<H) : S - utility H p r v y=(y - u) ^ 2 / 2 := by
      dsimp [S, u, utility]; rw [ite_eq_left yH]; ring
    have high y (hy : H≤y) : utility H p r v y≤V ∧ (utility H p r v y=V ↔ y=z) := by
      dsimp [V, utility]; rw [ite_eq_right hy.not_gt, ite_eq_right hz.not_gt]
      rcases le_or_gt (v - r) H with l|l
      · dsimp [z]; rw [max_eq_left l]; have a := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr l)
        constructor
        · nlinarith only [a, sq_nonneg (y - H)]
        · constructor
          · intro e; by_contra ne; nlinarith only [e, a, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
          · rintro rfl; rfl
      · dsimp [z]; rw [max_eq_right l.le]; constructor
        · nlinarith only [sq_nonneg (y - (v - r))]
        · constructor
          · intro e; by_contra ne; nlinarith only [e, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
          · rintro rfl; rfl
    have sign : (S≤V ↔ T≤v) ∧ (V≤S ↔ v≤T) := by
      have vH : utility H p r v H - S=(u - L) * (2 * H - L - u) / 2 := by
        dsimp [utility, S, u]; rw [ite_eq_right (lt_irrefl H)]
        linear_combination eq / 2
      have pos : 0<2 * H - L - u := by linarith only [uh, range.2.1]
      rcases le_or_gt (v - r) H with lh|rh
      · have zH : z=H := max_eq_left lh; dsimp [V]; rw [zH]; dsimp [T]
        have a : 0≤(u - L) * (2 * H - L - u) ↔ 0≤u - L := mul_nonneg_iff_of_pos_right pos
        have b : (u - L) * (2 * H - L - u)≤0 ↔ u - L≤0 := by
          constructor
          · intro h; by_contra! no; exact (mul_pos no pos).not_ge h
          · intro h; exact mul_nonpos_of_nonpos_of_nonneg h pos.le
        constructor
        · constructor
          · intro h; have z := a.1 (by linarith only [vH, h]); dsimp [u] at z; linarith
          · intro h; have z := a.2 (by dsimp [u]; linarith); linarith only [z, vH]
        · constructor
          · intro h; have z := b.1 (by linarith only [vH, h]); dsimp [u] at z; linarith
          · intro h; have z := b.2 (by dsimp [u]; linarith); linarith only [z, vH]
      · have gt : T<v := by dsimp [r] at rh; linarith only [tb, rh]
        have p1 : 0<u - L := by dsimp [T, u] at *; linarith only [gt]
        have strict : S<V := by nlinarith only [vH, mul_pos p1 pos, (high H le_rfl).1]
        exact ⟨iff_of_true strict.le gt.le, iff_of_false strict.not_ge gt.not_ge⟩
    have top y : utility H p r v y≤max S V := by
      rcases lt_or_ge y H with l|l
      · apply le_trans _ (le_max_left ..); nlinarith only [low y l, sq_nonneg (y - u)]
      · exact (high y l).1.trans (le_max_right ..)
    have below (vT : v≤T) : u<H := by dsimp [u, T] at *; linarith only [vT, range.2.1]
    constructor
    · rintro ⟨xn, w⟩; have hV := w z zn; change V≤_ at hV
      rcases lt_or_ge x H with l|l
      · left; have vs : V≤S := by nlinarith only [hV, low x l, sq_nonneg (x - u)]
        have vt := sign.2.1 vs; have a := w u un; have e := low u (below vt)
        refine ⟨vt, ?_⟩; by_contra ne
        nlinarith only [a, e, low x l, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · right; have xz := (high x l).2.1 (le_antisymm (high x l).1 hV); refine ⟨?_, xz⟩
        by_contra! no; have a := w u un; have e := low u (below no.le); have vs : S≤V := by
          nlinarith only [a, e, (high x l).1]
        exact no.not_ge (sign.1.1 vs)
    · rintro (⟨vt, hx⟩|⟨tv, hx⟩)
      · change x=u at hx; subst x; refine ⟨un, ?_⟩; intro y _; have z := top y
        rw [max_eq_left (sign.2.2 vt)] at z; nlinarith only [z, low u (below vt)]
      · change x=z at hx; subst x
        exact ⟨zn, fun y _ => (top y).trans (max_le (sign.1.2 tv) le_rfl)⟩
  · intro a b id l h; have tie := le_antisymm (h.2 L range.1.le) (l.2 H hp.le)
    dsimp [utility] at tie; rw [ite_eq_left range.2.1, ite_eq_right (lt_irrefl H)] at tie
    have br : b=r := by dsimp [r]; linarith only [id]
    refine ⟨?_, br⟩; rw [br] at tie; apply (mul_right_cancel₀ den.ne'); nlinarith only [tie, eq]

end MathlibExt.GameTheory.ThresholdDiscountHole
