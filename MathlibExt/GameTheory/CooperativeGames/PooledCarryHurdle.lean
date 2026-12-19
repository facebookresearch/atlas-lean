/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Pooling a below-hurdle investment with an investment past full catch-up -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PooledCarryHurdle

/-- **Full catch-up carried interest per unit of committed capital.** For hurdle $h>0$,
share $0<s<1$ and nonnegative profit $z$, the manager takes nothing up to $h$, then all excess
until its payout reaches fraction $s$ of total profit. Above catch-up it receives that
fraction. The positive part prevents a below-hurdle sleeve from owing negative carry.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.2, p. 210, specifies feasible
payoff agreements. The investment profit split is defined here. -/
def carry (h s z : ℝ) := min (max 0 (z - h)) (s * z)

/-- **Pooling can first destroy carry and then create it.** Suppose $0<l<h$, $0<s<1$
and $(1-s)v>h$. Invest fraction $t$ in the high-profit sleeve $v$, the rest in $l$.
Relative to settling the sleeves separately, the carry difference is zero at both
endpoints. In the open interval its sign changes once, at $T=(h-l)/((1-s)v-l)$:
negative below, positive above. The largest loss occurs uniquely when pooled profit
first reaches the hurdle; the largest gain occurs uniquely when pooled profit first
finishes catch-up. Thus a positive contribution from the low-profit sleeve need not
translate into a pooling gain at small high-sleeve weights.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.2, p. 210, describes a feasible
payoff set. The signed effect of pooled rather than separate settlement is derived here. -/
theorem pooling (h s l v : ℝ) (low : 0 < l) (under : l < h) (sh : s ∈ Set.Ioo 0 1)
    (aboveCap : h < (1 - s) * v) :
    let H := h / (1 - s); let z := fun t => l + (v - l) * t
    let gap := fun t => carry h s (z t) - ((1 - t) * carry h s l + t * carry h s v)
    let A := (h - l) / (v - l); let B := (H - l) / (v - l);
    let K := (1 - s) * v - l; let T := (h - l) / K
    0 < A ∧ A < T ∧ T < B ∧ B < 1 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, (gap t < 0 ↔ t < T) ∧ (0 < gap t ↔ T < t)) ∧
      gap 0=0 ∧ gap 1=0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, gap A ≤ gap t ∧ gap t ≤ gap B ∧
        (gap A=gap t ↔ t=A) ∧ (gap t=gap B ↔ t=B) := by
  intro H z gap A B K T
  have sp := sh.1; have rest := sub_pos.mpr sh.2; have hp := low.trans under
  have vp : 0 < v := pos_of_mul_pos_right (hp.trans aboveCap) rest.le
  have diff : 0 < v - l := by nlinarith only [under, aboveCap, mul_pos sp vp]
  have kp : 0 < K := by dsimp [K]; linarith only [under, aboveCap]
  have HH : H * (1 - s)=h := div_mul_cancel₀ _ rest.ne'
  have big : h < H := (lt_div_iff₀ rest).2 (by nlinarith only [mul_pos hp sp])
  have less : H < v := (div_lt_iff₀ rest).2 (by linarith only [aboveCap])
  have ea : A * (v - l)=h - l := div_mul_cancel₀ _ diff.ne'
  have eb : B * (v - l)=H - l := div_mul_cancel₀ _ diff.ne'
  have et : T * K=h - l := div_mul_cancel₀ _ kp.ne'
  have ap : 0 < A := div_pos (sub_pos.mpr under) diff
  have ab : A < B := (div_lt_div_iff_of_pos_right diff).2 (by linarith only [big])
  have bo : B < 1 := (div_lt_one diff).2 (by linarith only [less])
  have cl : carry h s l=0 := by
    dsimp [carry]
    rw [max_eq_left (sub_nonpos.mpr under.le), min_eq_left (mul_pos sp low).le]
  have cv : carry h s v=s * v := by
    dsimp [carry]
    rw [max_eq_right (by linarith only [less, big]),
      min_eq_right (by linarith only [aboveCap])]
  have f0 t (nn : 0 ≤ t) (cut : t ≤ A) : gap t= -s * v * t := by
    have le := mul_le_mul_of_nonneg_right cut diff.le; have non := mul_nonneg diff.le nn
    dsimp only [gap]; rw [cl, cv]; dsimp [carry, z]
    rw [max_eq_left (by linarith only [le, ea]),
      min_eq_left (mul_nonneg sp.le (by linarith only [non, low]))]; ring
  have f1 t (lo : A ≤ t) (hi : t ≤ B) : gap t=K * (t - T) := by
    have a := mul_le_mul_of_nonneg_right lo diff.le; have b := mul_le_mul_of_nonneg_right hi diff.le
    have zlo : h ≤ z t := by dsimp [z]; linarith only [a, ea]
    have zhi : z t ≤ H := by dsimp [z]; linarith only [b, eb]
    have zc := mul_le_mul_of_nonneg_right zhi rest.le
    dsimp only [gap]; rw [cl, cv]; dsimp only [carry]
    rw [max_eq_right (sub_nonneg.mpr zlo), min_eq_left (by linarith only [zc, HH])]
    dsimp [K, z] at et ⊢; linarith only [et]
  have f2 t (hi : B ≤ t) : gap t=s * l * (1 - t) := by
    have b := mul_le_mul_of_nonneg_right hi diff.le
    have hz : H ≤ z t := by dsimp [z]; linarith only [b, eb]
    have zc := mul_le_mul_of_nonneg_right hz rest.le
    dsimp only [gap]; rw [cl, cv]; dsimp only [carry]
    rw [max_eq_right (by linarith only [big, hz]), min_eq_right (by linarith only [HH, zc])]
    dsimp [z]; ring
  have sv := mul_pos sp vp; have sl := mul_pos sp low
  have ga : gap A < 0 := by rw [f0 A ap.le le_rfl]; nlinarith only [mul_pos sv ap]
  have gb : 0 < gap B := by rw [f2 B le_rfl]; exact mul_pos sl (sub_pos.mpr bo)
  have at' : A < T := by rw [f1 A le_rfl ab.le] at ga; nlinarith only [ga, kp]
  have tb : T < B := by rw [f1 B ab.le le_rfl] at gb; nlinarith only [gb, kp]
  refine ⟨ap, at', tb, bo, ?_, ?_, ?_, ?_⟩
  · intro t ht; rcases le_or_gt t A with le|gt
    · have neg : gap t < 0 := by rw [f0 t ht.1.le le]; nlinarith only [mul_pos sv ht.1]
      constructor <;> constructor <;> intro q <;> linarith only [neg, le, at', q]
    · rcases le_or_gt t B with le|ge
      · rw [f1 t gt.le le]; constructor <;> constructor <;> intro v <;>
          first
          | exact sub_neg.mp (neg_of_mul_neg_right v kp.le)
          | exact mul_neg_of_pos_of_neg kp (sub_neg.mpr v)
          | exact sub_pos.mp (pos_of_mul_pos_right v kp.le)
          | exact mul_pos kp (sub_pos.mpr v)
      · have pos : 0 < gap t := by rw [f2 t ge.le]; exact mul_pos sl (sub_pos.mpr ht.2)
        constructor <;> constructor <;> intro q <;> linarith only [tb, ge, pos, q]
  · rw [f0 0 le_rfl ap.le]; ring
  · rw [f2 1 bo.le]; ring
  · intro t ht; rcases lt_trichotomy t A with lo|eq|hi
    · have low' : gap A < gap t := by
        rw [f0 A ap.le le_rfl, f0 t ht.1 lo.le]
        nlinarith only [mul_lt_mul_of_pos_left lo sv]
      have neg : gap t ≤ 0 := by rw [f0 t ht.1 lo.le]; nlinarith only [mul_nonneg sv.le ht.1]
      exact ⟨low'.le, (neg.trans gb.le), iff_of_false low'.ne lo.ne,
        iff_of_false (neg.trans_lt gb).ne (lo.trans ab).ne⟩
    · subst t; exact ⟨le_rfl, (ga.trans gb).le, by simp, iff_of_false (ga.trans gb).ne ab.ne⟩
    · rcases lt_trichotomy t B with mid|eq|late
      · have l : gap A < gap t := by
          rw [f1 A le_rfl ab.le, f1 t hi.le mid.le]
          linarith only [mul_lt_mul_of_pos_left (sub_lt_sub_right hi T) kp]
        have r : gap t < gap B := by
          rw [f1 t hi.le mid.le, f1 B ab.le le_rfl]
          linarith only [mul_lt_mul_of_pos_left (sub_lt_sub_right mid T) kp]
        exact ⟨l.le, r.le, iff_of_false l.ne hi.ne', iff_of_false r.ne mid.ne⟩
      · subst t; exact ⟨(ga.trans gb).le, le_rfl, iff_of_false (ga.trans gb).ne ab.ne', by simp⟩
      · have r : gap t < gap B := by
          rw [f2 t late.le, f2 B le_rfl]
          linarith only [mul_lt_mul_of_pos_left (sub_lt_sub_left late 1) sl]
        have pos : 0 ≤ gap t := by rw [f2 t late.le]; exact mul_nonneg sl.le (sub_nonneg.mpr ht.2)
        exact ⟨ga.le.trans pos, r.le, iff_of_false (ga.trans_le pos).ne hi.ne',
          iff_of_false r.ne late.ne'⟩

end MathlibExt.GameTheory.PooledCarryHurdle
