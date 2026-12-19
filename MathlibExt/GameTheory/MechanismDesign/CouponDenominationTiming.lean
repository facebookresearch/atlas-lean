/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Two coupon denominations and the timing of redemption -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CouponDenominationTiming

/-- **Extra redemption gained by spending the larger coupon on this purchase.**
Two coupons with faces $s$ and $1-s$, where $0≤s≤1/2$, each cover one purchase.
A purchase of size $x$ pays back no more than its price; unused face expires.
Neither coupon can be split or combined with its partner.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
random choices. The coupon and spending model is specified here. -/
def lift (s x : ℝ) := min x (1 - s) - min x s

/-- **Advance knowledge of both purchases calls for a smaller low-denomination coupon.**
Two independent purchase sizes are uniform on the unit interval. Use exactly one
coupon per purchase. If tomorrow's spending is not yet known and the two faces
are distinct, the larger coupon is weakly preferred today exactly at purchases
of at least one half; this threshold does not change with the denomination split.
If both purchases are known first, assigning the larger coupon to the larger
purchase is optimal. Write the two mean redemptions as the sum of the two
fixed-order means and the positive switching gain, or as the integrated tails
of the smaller and larger purchases, respectively. Their unique maximizing
smaller faces are $1/3$ and $1-\sqrt{2}/2$. Advance information strictly increases
the best mean redemption, even after both designs choose their own denominations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the independent
randomization convention. The redemption choices and optimal splits are derived here. -/
theorem design :
    let I := Set.Icc (0 : ℝ) (1 / 2)
    let avg := fun a : ℝ => a - a ^ 2 / 2
    let seq := fun s : ℝ => avg s + avg (1 - s) + (1 / 2 - s) ^ 2 / 2 + s * (1 / 2 - s)
    let full := fun s : ℝ => s - s ^ 2 + s ^ 3 / 3 + (1 - s) - (1 - s) ^ 3 / 3
    let o := 1 - Real.sqrt 2 / 2
    (∀ s ∈ I, s<1 / 2 → ∀ x : ℝ, (avg (1 - s) - avg s≤lift s x ↔ 1 / 2≤x)) ∧
      (∀ s ∈ I,∀ x y : ℝ, x≤y → min x (1 - s) + min y s≤min x s + min y (1 - s)) ∧
      o ∈ I ∧ o<1 / 3 ∧ (∀ s ∈ I, seq s≤seq (1 / 3) ∧ (seq s=seq (1 / 3) ↔ s=1 / 3)) ∧
        (∀ s ∈ I, full s≤full o ∧ (full s=full o ↔ s=o)) ∧ seq (1 / 3)<full o := by
  intro I avg seq full o
  have root := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)
  have nn := Real.sqrt_nonneg (2 : ℝ)
  have irr : o ∈ I := by dsimp [o]; constructor <;> nlinarith
  have below : o<1 / 3 := by dsimp [o]; nlinarith only [root, nn, sq_nonneg (Real.sqrt 2 - 4 / 3)]
  have stat : 2 * o ^ 2 - 4 * o + 1=0 := by dsimp [o]; nlinarith only [root]
  have opt s (hs : s ∈ I) : full s≤full o ∧ (full s=full o ↔ s=o) := by
    have diff : full o - full s=(s - o) ^ 2 * (2 - (4 * o + 2 * s) / 3) := by
      dsimp [full]; nlinarith only [congrArg ((o - s)*·) stat]
    have pos : 0<2 - (4 * o + 2 * s) / 3 := by linarith [hs.2, irr.2]
    refine ⟨by linarith only [diff, mul_nonneg (sq_nonneg (s - o)) pos.le], ?_, ?_⟩
    · intro h; by_contra ne
      nlinarith only [diff, h, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) pos]
    · rintro rfl; rfl
  refine ⟨?_, ?_, irr, below, ?_, opt, ?_⟩
  · intro s hs lt x; dsimp [avg, lift]; by_cases lo : x≤s
    · rw [min_eq_left lo, min_eq_left (by linarith : x≤1 - s)]; constructor <;> intro h <;> linarith
    · rw [min_eq_right (le_of_not_ge lo)]; rcases le_total x (1 - s) with h | h
      · rw [min_eq_left h]; constructor <;> intro e <;> linarith
      · rw [min_eq_right h]; constructor <;> intro e <;> linarith
  · intro s hs x y xy; have a := hs.2
    simp only [min_def]; split_ifs <;> linarith
  · intro s _
    have e : seq (1 / 3) - seq s=3 / 2 * (s - 1 / 3) ^ 2 := by dsimp [seq, avg]; ring
    exact ⟨by nlinarith only [e, sq_nonneg (s - 1 / 3)],⟨fun h => by
      by_contra ne
      nlinarith only [e, h, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)],
      fun h => by rw [h]⟩⟩
  · have feasible : (1 / 3 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
    exact lt_of_lt_of_le (by norm_num [full, seq, avg] : seq (1 / 3)<full (1 / 3))
      (opt _ feasible).1

end MathlibExt.GameTheory.CouponDenominationTiming
