/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Incidence of per-journey transfers between connecting carriers -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.InterlineClearingIncidence

/-- **Receipts on local and connecting passengers.** At own fare $p$, local demand is
$L-ap$, while the connecting flow at other fare $q$ is $T-p-q$. Unit operating cost is
$c$. The operator pays an additional $t$ per connecting passenger to the other operator;
the other operator uses $-t$. The formulas are for the affine demand segment. Travel
volumes have their passenger interpretation only where both relevant demands are nonnegative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.6, p. 166, compares traffic
networks. The connecting fare and settlement receipts are defined here. -/
def cash (L a T c t p q : ℝ) := (p - c) * (L - a * p) + (p - c - t) * (T - p - q)

/-- **A budget-balanced through-ticket transfer need not leave the total fare fixed.**
Take positive local demand slopes $a,b$. Start at stationary fares $p,q$ for a clearing
payment $t$ by the first carrier. Increasing the payment by $e>0$ raises the first fare
by $eX$ and lowers the second by $eY$, where $D=4(1+a)(1+b)-1$,
$X=(3+2b)/D$ and $Y=(3+2a)/D$. These are the unique new stationary fares. Each carrier
loses its own $1+$ local slope times the squared distance by choosing another fare
against the new fare of its partner, on the affine segment. The joint fare rises if
$b>a$, falls if $b<a$ and is unchanged at equality. Conversely one measured nonzero
clearing change identifies $a=(1+Y)/(2X)-1$ and $b=(1+X)/(2Y)-1$ without observing
local demand intercepts. These are interior comparisons, not a claim of positive demand
for arbitrary prices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.6, p. 166, concerns changes
on a traffic network. The clearing-payment incidence and inverse are derived here. -/
theorem incidence (L R T c k a b t e p q : ℝ) (ap : 0 < a) (bp : 0 < b) (up : 0 < e)
    (first : 2 * (1 + a) * p + q = L + T + (1 + a) * c + t)
    (second : p + 2 * (1 + b) * q = R + T + (1 + b) * k - t) :
    let D := 4 * (1 + a) * (1 + b) - 1; let X := (3 + 2 * b) / D; let Y := (3 + 2 * a) / D
    let P := p + e * X; let Q := q - e * Y
    (∀ u v, (2 * (1 + a) * u + v=L + T + (1 + a) * c + (t + e) ∧
      u + 2 * (1 + b) * v=R + T + (1 + b) * k - (t + e)) ↔ u=P ∧ v=Q) ∧
      (∀ u, cash L a T c (t + e) P Q - cash L a T c (t + e) u Q=(1 + a) * (u - P) ^ 2) ∧
      (∀ v, cash R b T k (-(t + e)) Q P - cash R b T k (-(t + e)) v P=(1 + b) * (v - Q) ^ 2) ∧
      p < P ∧ Q < q ∧ (P + Q=p + q ↔ a=b) ∧ (p + q < P + Q ↔ a < b) ∧
      a=(1 + (q - Q) / e) / (2 * ((P - p) / e)) - 1 ∧
      b=(1 + (P - p) / e) / (2 * ((q - Q) / e)) - 1 := by
  intro D X Y P Q
  have dp : 0 < D := by dsimp [D]; nlinarith only [ap, bp, mul_pos ap bp]
  have xp : 0 < X := div_pos (by linarith) dp
  have yp : 0 < Y := div_pos (by linarith) dp
  have eqX : X * D=3 + 2 * b := div_mul_cancel₀ _ dp.ne'
  have eqY : Y * D=3 + 2 * a := div_mul_cancel₀ _ dp.ne'
  have slopeX : 2 * (1 + a) * X - Y=1 := by
    apply mul_right_cancel₀ dp.ne'; dsimp [D] at eqX eqY ⊢
    linear_combination 2 * (1 + a) * eqX - eqY
  have slopeY : 2 * (1 + b) * Y - X=1 := by
    apply mul_right_cancel₀ dp.ne'; dsimp [D] at eqX eqY ⊢
    linear_combination 2 * (1 + b) * eqY - eqX
  have row : 2 * (1 + a) * P + Q=L + T + (1 + a) * c + (t + e) := by
    dsimp [P, Q]; linear_combination first + e * slopeX
  have col : P + 2 * (1 + b) * Q=R + T + (1 + b) * k - (t + e) := by
    dsimp [P, Q]; linear_combination second - e * slopeY
  have gap : (P + Q) - (p + q)=e * (2 * (b - a)) / D := by
    apply (eq_div_iff dp.ne').2; dsimp [P, Q]; linear_combination e * eqX - e * eqY
  have difP : (P - p) / e=X := by apply (div_eq_iff up.ne').2; dsimp [P]; ring
  have difQ : (q - Q) / e=Y := by apply (div_eq_iff up.ne').2; dsimp [Q]; ring
  refine ⟨?_, ?_, ?_, by dsimp [P]; linarith only [mul_pos up xp],
    by dsimp [Q]; linarith only [mul_pos up yp], ?_, ?_, ?_, ?_⟩
  · intro u v; constructor
    · rintro ⟨l, h⟩; have one : D * (u - P)=0 := by
        dsimp [D]; linear_combination 2 * (1 + b) * (l - row) - (h - col)
      have same := sub_eq_zero.mp ((mul_eq_zero.mp one).resolve_left dp.ne')
      exact ⟨same, by rw [same] at l; linarith only [l, row]⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨row, col⟩
  · intro u; dsimp [cash]; linear_combination (u - P) * row
  · intro v; dsimp [cash]; linear_combination (v - Q) * col
  · rw [← sub_eq_zero, gap, div_eq_zero_iff, or_iff_left dp.ne', mul_eq_zero, or_iff_right up.ne',
      mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0), sub_eq_zero, eq_comm]
  · rw [← sub_pos, gap, div_pos_iff_of_pos_right dp, mul_pos_iff_of_pos_left up,
      mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ)<2), sub_pos]
  · rw [difP, difQ]; apply eq_sub_of_add_eq; apply (eq_div_iff (mul_pos (by norm_num) xp).ne').2
    linarith only [slopeX]
  · rw [difP, difQ]; apply eq_sub_of_add_eq; apply (eq_div_iff (mul_pos (by norm_num) yp).ne').2
    linarith only [slopeY]

end MathlibExt.GameTheory.InterlineClearingIncidence
