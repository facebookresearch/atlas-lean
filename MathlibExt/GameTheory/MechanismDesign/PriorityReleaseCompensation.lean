/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Paying an entrant when a priority sale is blocked -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PriorityReleaseCompensation

/-- **Expected proceeds from a binding bid subject to public priority release.**
A bidder with public use value $V$ posts $p$ between zero and one. A public lottery
releases the item to it with probability $p$; otherwise a standby buyer purchases
at the same bid. When blocked the entrant gets $b$ from the seller. The ordered pair
is the entrant's expected gain before its fixed entry cost and the seller's expected
net receipt conditional on entry. Outside both transactions the entrant earns zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
payoffs. The public lottery, matching payment and bid choice are specified here. -/
def proceeds (V b p : ℝ) : ℝ × ℝ := (p * (V - p) + (1 - p) * b, p - (1 - p) * b)

/-- **The cheapest inducement to submit a bid is also the seller's best among all inducements.**
Take public use value strictly between zero and one and a benchmark payment $0<B<V$.
Set the fixed submission cost to $B+[(V-B)/2]^2$ and let a bidder enter when indifferent.
At any nonnegative blocked-bid payment, the sole best conditional bid is half the
positive part of value minus payment. Entry occurs exactly from $B$ upwards. Among
those policies the seller uniquely maximizes net receipts at $B$, even though increasing
the payment can lower the sale price as well as raise the compensation. The best
receipt is strictly negative exactly when $(V-B)(1+B)<2B$; declining to hold this
sale instead yields zero. Comparisons of receipts are conditional on inducing entry.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses feasible
unilateral choices. The entry cutoff and seller's loss criterion are established here. -/
theorem entry (V B : ℝ) (values : 0 < B ∧ B < V ∧ V < 1) :
    let q := fun b : ℝ => max 0 ((V - b) / 2); let C := B + ((V - B) / 2) ^ 2
    let ok := fun b : ℝ => C ≤ (proceeds V b (q b)).1
    let take := fun b : ℝ => (proceeds V b (q b)).2
    (∀ b≥0, q b ∈ Set.Ico 0 1 ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ((∀ z ∈ Set.Icc (0 : ℝ) 1, (proceeds V b z).1≤(proceeds V b p).1) ↔ p=q b)) ∧
      (∀ b≥0, ok b ↔ B≤b) ∧ (∀ b≥0, ok b → take b≤take B ∧ (take b=take B ↔ b=B)) ∧
      (take B<0 ↔ (V - B) * (1 + B)<2 * B) := by
  intro q C ok take
  have box b (hb : 0≤b) : q b ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨le_max_left .., max_lt zero_lt_one (by linarith only [values.2.2, hb])⟩
  have gain b p (hp : 0≤p) : (proceeds V b (q b)).1 - (proceeds V b p).1 ≥ (p - q b) ^ 2 := by
    dsimp [proceeds, q]; rcases le_total 0 ((V - b) / 2) with l|r
    · rw [max_eq_right l]; nlinarith only
    · rw [max_eq_left r]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hp (show V - b≤0 by linarith)]
  have form : q B=(V - B) / 2 := max_eq_right (by linarith only [values.2.1])
  have base : (proceeds V B (q B)).1=C := by rw [form]; dsimp [C, proceeds]; ring
  have thresh b (hb : 0≤b) : ok b ↔ B≤b := by
    constructor
    · intro qualifies; by_contra no
      have z := mul_pos (sub_pos.mpr (box b hb).2) (sub_pos.mpr (lt_of_not_ge no))
      have better := gain B (q b) (box b hb).1; rw [base] at better; change C≤_ at qualifies
      dsimp [proceeds] at better qualifies
      nlinarith only [better, qualifies, z, sq_nonneg (q b - q B)]
    · intro h; have inc := mul_nonneg (sub_nonneg.mpr (box B values.1.le).2.le) (sub_nonneg.mpr h)
      have top := gain b (q B) (box B values.1.le).1; change C≤_; rw [← base]
      dsimp [proceeds] at *; nlinarith only [top, inc, sq_nonneg (q B - q b)]
  refine ⟨?_, thresh, ?_, ?_⟩
  · intro b hb; refine ⟨box b hb, ?_⟩; intro p hp; constructor
    · intro opt; have h := opt (q b) ⟨(box b hb).1, (box b hb).2.le⟩
      have g := gain b p hp.1; nlinarith only [g, h, sq_nonneg (p - q b)]
    · rintro rfl z hz; have g := gain b z hz.1; linarith only [g, sq_nonneg (z - q b)]
  · intro b hb h; have le := (thresh b hb).1 h
    rcases le.eq_or_lt with rfl|lt
    · simp
    · have mono : q b≤q B := max_le_max_left _ (by linarith only [lt])
      have pos := mul_pos (sub_pos.mpr (box b hb).2) (sub_pos.mpr lt)
      have saved := mul_nonneg (sub_nonneg.mpr mono) (show 0≤1 + B by linarith only [values.1])
      have more : take b<take B := by dsimp [take, proceeds]; nlinarith only [pos, saved]
      exact ⟨more.le,⟨fun e => (more.ne e).elim, fun e => (lt.ne e.symm).elim⟩⟩
  · dsimp [take, proceeds]; rw [form]; constructor <;> intro h <;> nlinarith only [h]

end MathlibExt.GameTheory.PriorityReleaseCompensation
