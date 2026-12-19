/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real

/-- **Sharp multiplier for the pointwise quartic reflection certificate.**
Put $s=1+\sqrt3$, $L=(s-\sqrt{s^2-4})/2$ and $H=(s+\sqrt{s^2-4})/2$. Then
$0<L<1<H$, and the real roots of $c^4-2c^3-2c+1$ are exactly $L$ and $H$. For a nonnegative
multiplier $c$, the quadratic $(1-c^4)x^2+4(1+c^3)x+6(1-c^2)$ is nonnegative at every
real $x$ exactly when $c\le L$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.14, p. 316, referring to inequality (10.20) in the proof of
Lemma 10.43, p. 303. Exercise 10.14 states that the largest such $c$ is the smaller real root
of $c^4-2c^3-2c+1$, $c\approx .435$, and leaves the proof to the reader. The proof, the closed
forms of $L$ and $H$, the fact that they are the only real roots, and the bound $1<H$ are derived
here. -/
theorem quartic_reflection_cutoff :
    let s := 1 + sqrt 3
    let L := (s - sqrt (s^2-4))/2
    let H := (s + sqrt (s^2-4))/2
    0 < L ∧ L < 1 ∧ 1 < H ∧
      (∀ c : ℝ, c^4-2*c^3-2*c+1 = 0 ↔ c=L ∨ c=H) ∧
      ∀ c : ℝ, 0 ≤ c → ((∀ x : ℝ, 0 ≤ (1-c^4)*x^2+4*(1+c^3)*x+6*(1-c^2)) ↔ c≤L) := by
  intro s L H
  have three := sq_sqrt (by norm_num : (0:ℝ)≤3)
  have sp : 2<s := by dsimp only [s]; nlinarith only [three,sqrt_nonneg 3]
  have dp : 0<s^2-4 := by nlinarith only [sp,mul_pos (sub_pos.mpr sp) (show 0<s+2 by linarith)]
  have root := sq_sqrt dp.le; have non := sqrt_pos.mpr dp
  have hp : 1<H := by dsimp only [H]; linarith
  have prod : L*H=1 := by dsimp only [L,H]; nlinarith only [root]
  have lp : 0<L := by apply pos_of_mul_pos_left (b := H) _ (by linarith); rw [prod]; norm_num
  have lt : L<1 := by nlinarith only [prod,hp,mul_pos lp (sub_pos.mpr hp)]
  let B c := c^2-(1-sqrt 3)*c+1
  have bp c : 0<B c := by
    dsimp only [B]; nlinarith only [three,sq_nonneg (2*c-(1-sqrt 3)),sqrt_nonneg 3]
  have sum : L+H=s := by dsimp only [L,H]; ring
  have factor c : c^4-2*c^3-2*c+1=(c-L)*(c-H)*B c := by
    rw [show (c-L)*(c-H)=c^2-(L+H)*c+L*H by ring,sum,prod]; dsimp only [s,B];
    linear_combination c^2*three
  refine ⟨lp,lt,hp,fun c => ?_,?_⟩
  · rw [factor]; simp [mul_eq_zero,(bp c).ne',sub_eq_zero]
  intro c cp; let A := 1-c^4; let b := 4*(1+c^3); let C := 6*(1-c^2)
  have disc : 4*A*C-b^2 = 8*(1+c)^2*((c-L)*(c-H)*B c) := by rw [← factor]; dsimp [A,b,C]; ring
  change (∀ x,0≤A*x^2+b*x+C) ↔ _
  constructor
  · intro h; have h0 := h 0; dsimp only [C] at h0; have c1 : c≤1 := by nlinarith [sq_nonneg (c-1)]
    have D := discrim_le_zero (fun x => by simpa only [← sq] using h x)
    dsimp [discrim] at D; by_contra! ne
    have neg := mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sub_pos.mpr ne) (sub_neg.mpr (c1.trans_lt hp))) (bp c)
    have := mul_neg_of_pos_of_neg (show 0<8*(1+c)^2 by positivity) neg; nlinarith only [disc,D,this]
  · intro cl x; have c1 := cl.trans_lt lt
    have a0 : 0<A := by dsimp only [A]; exact sub_pos.mpr (pow_lt_one₀ cp c1 (by decide))
    have pos := mul_nonneg (show 0≤8*(1+c)^2 by positivity)
      (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr cl)
        (sub_nonpos.mpr (c1.le.trans hp.le))) (bp c).le)
    apply nonneg_of_mul_nonneg_right (a := 4*A) _ (by positivity)
    nlinarith only [sq_nonneg (2*A*x+b),disc,pos]

end MathlibExt.Complexity
