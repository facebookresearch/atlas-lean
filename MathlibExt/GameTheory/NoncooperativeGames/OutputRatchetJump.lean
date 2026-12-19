/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A first-period raise can extinguish subsequent effort -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OutputRatchetJump

/-- **Discounted earnings net of effort under a personal output target.** Effort in
each period costs half its square. The first wage is $p$ per unit; next period the
worker receives rate $v$ only on output above their own first-period output. Output
below the inherited target incurs no additional financial penalty. The discount is $d$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
choices by their payoffs. The two output dates and target-based payment are defined here. -/
def net (p v d x y : ℝ) := p * x - x ^ 2 / 2 + d * (v * max 0 (y - x) - y ^ 2 / 2)

/-- **Raising the first piece rate can switch the second effort from full to zero.**
Fix $v>0$ and $0<d<1$ and let the first rate vary between $dv$ and $v$. Below the
interior threshold $(1+d)v/2$ the unique best effort path has an intentionally low
baseline and positive second output. Above it the unique optimum raises the baseline
and abandons work in the second period. At the threshold exactly these two separated
plans tie: none of the intermediate effort pairs is also optimal. The first effort
jump is $dv$, even for arbitrarily small changes in the rate across the threshold.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns comparing
unilateral incentives. The effort jump under the endogenous benchmark is proved here. -/
theorem paths (v d : ℝ) (rate : 0 < v) (discount : d ∈ Set.Ioo 0 1) :
    let T := (1 + d) * v / 2
    d * v<T ∧ T<v ∧ ∀ p, d * v<p → p<v → ∀ x y,
      ((0≤x ∧ 0≤y ∧ ∀ u w, 0≤u → 0≤w → net p v d u w≤net p v d x y) ↔
        (p≤T ∧ x=p - d * v ∧ y=v) ∨ (T≤p ∧ x=p ∧ y=0)) := by
  intro T; have dv := mul_pos discount.1 rate
  have room := mul_pos (sub_pos.mpr discount.2) rate
  refine ⟨by dsimp [T]; linarith only [room], by dsimp [T]; linarith only [room], ?_⟩
  intro p lp pv x y
  let a := p - d * v; have pos : 0<a := sub_pos.mpr lp
  have av : a<v := by dsimp [a]; linarith only [dv, pv]
  have pp : 0<p := lt_trans dv lp
  let A := net p v d a v; let B := net p v d p 0
  have AA : A=a ^ 2 / 2 + d * v ^ 2 / 2 := by
    dsimp [A, net]; rw [max_eq_right (sub_nonneg.mpr av.le)]; dsimp [a]; ring
  have BB : B=p ^ 2 / 2 := by dsimp [B, net]; rw [max_eq_left (by linarith : (0 : ℝ) - p≤0)]; ring
  have diff : A - B=d * v * (T - p) := by rw [AA, BB]; dsimp [a, T]; ring
  have ab : B≤A ↔ p≤T := by rw [← sub_nonneg, diff, mul_nonneg_iff_of_pos_left dv, sub_nonneg]
  have ba : A≤B ↔ T≤p := by
    rw [← sub_nonpos, diff]; constructor
    · intro h; by_contra! no; exact (mul_pos dv (sub_pos.mpr no)).not_ge h
    · intro h; exact mul_nonpos_of_nonneg_of_nonpos dv.le (sub_nonpos.mpr h)
  have top u w : net p v d u w≤max A B := by
    dsimp [net]; rcases le_or_gt w u with lo|hi
    · rw [max_eq_left (sub_nonpos.mpr lo)]; apply le_trans _ (le_max_right ..)
      nlinarith only [BB, sq_nonneg (u - p), mul_nonneg discount.1.le (sq_nonneg w)]
    · rw [max_eq_right (sub_nonneg.mpr hi.le)]; apply le_trans _ (le_max_left ..)
      dsimp [a] at AA
      nlinarith only [AA, sq_nonneg (u - (p - d * v)),
        mul_nonneg discount.1.le (sq_nonneg (w - v))]
  constructor
  · rintro ⟨_, _, win⟩; have ha := win a v pos.le rate.le; have hb := win p 0 pp.le le_rfl
    change A≤_ at ha; change B≤_ at hb
    rcases le_or_gt y x with lo|hi
    · have loss : B - net p v d x y=(x - p) ^ 2 / 2 + d * y ^ 2 / 2 := by
        rw [BB]; dsimp [net]; rw [max_eq_left (sub_nonpos.mpr lo)]; ring
      have xn := sq_nonneg (x - p); have yn := mul_nonneg discount.1.le (sq_nonneg y)
      right; refine ⟨ba.1 (by linarith only [ha, loss, xn, yn]), ?_, ?_⟩
      · by_contra ne; nlinarith only [hb, loss, yn, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · by_contra ne; nlinarith only [hb, loss, xn, mul_pos discount.1 (sq_pos_of_ne_zero ne)]
    · have loss : A - net p v d x y=(x - a) ^ 2 / 2 + d * (y - v) ^ 2 / 2 := by
        rw [AA]; dsimp [net]; rw [max_eq_right (sub_nonneg.mpr hi.le)]; dsimp [a]; ring
      have xn := sq_nonneg (x - a); have yn := mul_nonneg discount.1.le (sq_nonneg (y - v))
      left; refine ⟨ab.1 (by linarith only [hb, loss, xn, yn]), ?_, ?_⟩
      · by_contra ne; nlinarith only [ha, loss, yn, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · by_contra ne
        nlinarith only [ha, loss, xn, mul_pos discount.1 (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  · rintro (⟨h, rfl, rfl⟩|⟨h, rfl, rfl⟩)
    · exact ⟨pos.le, rate.le, fun u w _ _ => (top u w).trans (max_le le_rfl (ab.2 h))⟩
    · exact ⟨pp.le, le_rfl, fun u w _ _ => (top u w).trans (max_le (ba.2 h) le_rfl)⟩

end MathlibExt.GameTheory.OutputRatchetJump
