/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A forecast used both for scoring and for pricing the forecaster's own trade -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReportPricedPosition

/-- **Expected score and trading proceeds at one's own reported price.** A forecaster
assigns probability $p$ to a binary event and reports $r$ between zero and one. It
receives minus squared prediction error and chooses a signed position $x$ in a unit
claim on the event, bought or sold at price $r$. Execution costs $cx^2/2$ plus a
levy $t$ on each unit of absolute position. The score and trade settle on the same
event. A bounded position may be positive, negative or zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
actions. The combined score and report-priced trade are specified here. -/
def net (p c t r x : ℝ) := -p * (1 - r) ^ 2 - (1 - p) * r ^ 2 + (p - r) * x - c * x ^ 2 / 2 - t*|x|

/-- **The smallest honesty-restoring levy leaves two distorted trades optimal.**
 Let the effort-free side position have positive cap $H$ and let
$0<c<1/2$. The belief $p$ lies in $[H/2,1-H/2]$, so both extremal report shifts are
available. For every real per-unit levy $t$ (negative for a rebate), take the report from $[0,1]$
and the trade from $[-H,H]$. Below $(1-2c)H/4$ every optimum takes the full cap in
either direction. Above that levy only an honest report with no position is best.
At equality the optimal trades are exactly $-H,0,H$: the forecaster never wants an
intermediate nonzero position. In all cases the report equals $p-x/2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns a player's
choice of action. The levy threshold and all boundary choices are derived here. -/
theorem fee (p c H t : ℝ) (cap : 0 < H) (curv : c ∈ Set.Ioo 0 (1 / 2))
    (room : H / 2 ≤ p ∧ p ≤ 1 - H / 2) :
    let m := (1 - 2 * c) / 4; let cut := m * H
    let ok := fun r x : ℝ => r ∈ Set.Icc 0 1 ∧ |x|≤H
    0<cut ∧ ∀ r x, (ok r x ∧ ∀ s y, ok s y → net p c t s y≤net p c t r x) ↔
      r=p - x / 2 ∧ ((cut≤t ∧ x=0) ∨ (t≤cut ∧ |x|=H)) := by
  intro m cut ok; have mp : 0<m := by dsimp [m]; linarith only [curv.2]
  have cp : 0<cut := mul_pos mp cap
  let W := fun z : ℝ => m * z ^ 2 - t * z
  have form r x : net p c t r x=net p c t p 0 + W |x|-(r - p + x / 2) ^ 2 := by
    dsimp [net, W, m]; rw [sq_abs, abs_zero]; ring
  have allow x (hx : |x|≤H) : ok (p - x / 2) x := by
    have d := abs_le.mp hx
    exact ⟨⟨by linarith only [d.2, room.1], by linarith only [d.1, room.2]⟩, hx⟩
  have yes : ok p 0 := by simpa using allow 0 (by simp [cap.le])
  have capPay := form (p - H / 2) H; rw [abs_of_pos cap] at capPay
  have spread z (zp : 0<z) (less : z<H) : W z<max 0 (W H) := by
    have chord : z * W H - H * W z=m * z * H * (H - z) := by dsimp [W]; ring
    have diff := mul_pos (mul_pos (mul_pos mp zp) cap) (sub_pos.mpr less)
    rcases le_or_gt (W H) 0 with lo|hi
    · rw [max_eq_left lo]; by_contra! no
      nlinarith only [chord, diff, mul_nonpos_of_nonneg_of_nonpos zp.le lo, mul_nonneg cap.le no]
    · rw [max_eq_right hi.le]; by_contra! no
      nlinarith only [chord, diff, mul_nonneg cap.le (sub_nonneg.mpr no),
        mul_pos (sub_pos.mpr less) hi]
  have bound z (box : z ∈ Set.Icc 0 H) : W z≤max 0 (W H) := by
    rcases box.1.eq_or_lt with eq|g
    · subst z; simp [W]
    · rcases box.2.eq_or_lt with eq|l
      · subst z; exact le_max_right ..
      · exact (spread z g l).le
  have tie : W H=(cut - t) * H := by dsimp [W, cut]; ring
  refine ⟨cp, ?_⟩; intro r x; constructor
  · rintro ⟨legal, win⟩
    have alt := win (p - x / 2) x (allow x legal.2); rw [form (p - x / 2) x, form r x] at alt
    have fixed : r=p - x / 2 := by
      by_contra ne; have z : r - p + x / 2≠0 := fun h => ne (by linarith only [h])
      nlinarith only [alt, sq_pos_of_ne_zero z]
    have low := win p 0 yes
    have hi := win (p - H / 2) H (allow H (by rw [abs_of_pos cap]))
    rw [form r x] at low hi
    have best : max 0 (W H)≤W |x| := max_le (by nlinarith only [low, sq_nonneg (r - p + x / 2)])
        (by nlinarith only [hi, capPay, sq_nonneg (r - p + x / 2)])
    refine ⟨fixed, ?_⟩; by_cases z : x=0
    · subst x; left; refine ⟨?_, rfl⟩; have h := (le_max_right ..).trans best
      simp [W] at h; by_contra! no; nlinarith only [h, mul_pos (sub_pos.mpr no) cap, tie]
    · right; have e : |x|=H := by
        by_contra ne; exact (spread _ (abs_pos.mpr z) (lt_of_le_of_ne legal.2 ne)).not_ge best
      rw [e] at best; have h := (le_max_left ..).trans best; rw [tie] at h
      exact ⟨by by_contra! no; exact (mul_neg_of_neg_of_pos (sub_neg.mpr no) cap).not_ge h, e⟩
  · rintro ⟨rfl, choice⟩
    have hx : |x|≤H := by
      rcases choice with ⟨_, rfl⟩|⟨_, h⟩
      · simpa only [abs_zero] using cap.le
      · exact h.le
    refine ⟨allow x hx, ?_⟩; intro s y hy; have b := bound |y| ⟨abs_nonneg _, hy.2⟩
    rw [form s y, form (p - x / 2) x]; have e : W |x|=max 0 (W H) := by
      rcases choice with ⟨l, rfl⟩|⟨l, h⟩
      · have wh : W H≤0 := by
          rw [tie]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) cap.le
        rw [max_eq_left wh]; simp [W]
      · rw [h, max_eq_right (by rw [tie]; exact mul_nonneg (sub_nonneg.mpr l) cap.le)]
    rw [e]; nlinarith only [b, sq_nonneg (s - p + y / 2)]

end MathlibExt.GameTheory.ReportPricedPosition
