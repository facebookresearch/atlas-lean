/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Relative performance pay with effort in the comparison index -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PeerIndexedEffort

/-- **Variance of indexed pay.** Own output has two independent unit-variance shocks,
with loadings $a,b$. The benchmark carries the first shock with loading one and no
second shock. With pay coefficients $x,y$, compensation variance is
$(ax+y)^2+(bx)^2$. Mean own output is effort and mean benchmark output is $g$ times
effort. Negative coefficients and an unrestricted fixed transfer are permitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, concerns surplus.
The two linear performance measures and their pay variance are defined here. -/
def risk (a b x y : ℝ) := (a * x + y) ^ 2 + (b * x) ^ 2

/-- **Optimal benchmark exposure when the benchmark responds to effort.** Let $b>0$,
$g≥0$, and assume strictly positive cost curvature $c$, risk penalty $h$ and marginal
product $v$. The worker's quadratic effort cost and mean-variance preferences give
unique net effort $(x+gy)/c$. With the salary set at reservation utility, joint net
surplus is output value less effort cost and half the variance times $h$. Write
$A=(1-ag)^2+(bg)^2$ and $J=b^2g-a(1-ag)$. For effort $e$, minimum variance equals
$b^2(ce)^2/A$, uniquely at $y=Jce/A$, $x=ce-gy$. The optimal effort is
$v/(c+hc^2b^2/A)$. At that effort the benchmark coefficient is positive exactly when
$g(a^2+b^2)>a$. Effort is a signed intensity; the optimal intensity is strictly positive.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, evaluates value.
The contaminated benchmark, implementation cost and optimal pay are proved here. -/
theorem contract (a b g c h v : ℝ) (noise : 0 < b) (feedback : 0 ≤ g) (effort : 0 < c)
    (aversion : 0 < h) (value : 0 < v) :
    let A := (1 - a * g) ^ 2 + (b * g) ^ 2; let J := b ^ 2 * g - a * (1 - a * g)
    let Y := fun e => J * (c * e) / A
    let X := fun e y => c * e - g * y; let D := c + h * c ^ 2 * b ^ 2 / A; let E := v / D
    let net := fun e y => v * e - c * e ^ 2 / 2 - h * risk a b (X e y) y / 2
    (∀ x y z : ℝ, let k := x + g * y
      let worker := fun e : ℝ => z + k * e - c * e ^ 2 / 2 - h * risk a b x y / 2
      ∀ e, worker e ≤ worker (k / c) ∧ (worker e=worker (k / c) ↔ e=k / c)) ∧
      (∀ e y, risk a b (X e y) y=b ^ 2 * (c * e) ^ 2 / A + A * (y - Y e) ^ 2) ∧ 0 < E ∧ E < v / c ∧
      (Y E > 0 ↔ a < g * (a ^ 2 + b ^ 2)) ∧ ∀ e y, net E (Y E) - net e y=
        D * (e - E) ^ 2 / 2 + h * A * (y - Y e) ^ 2 / 2 ∧ (net e y=net E (Y E) ↔ e=E ∧ y=Y E) := by
  intro A J Y X D E net
  have pa : 0 < A := by
    rcases eq_or_lt_of_le feedback with z|p
    · dsimp [A]; rw [← z]; norm_num
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos noise p))
  have extra : 0 < h * c ^ 2 * b ^ 2 / A := by positivity
  have pd : 0 < D := add_pos effort extra
  have ep : 0 < E := div_pos value pd; have slope : E * D=v := div_mul_cancel₀ _ pd.ne'
  have expand e y : risk a b (X e y) y=b ^ 2 * (c * e) ^ 2 / A + A * (y - Y e) ^ 2 := by
    dsimp [X, Y, risk]; field_simp [pa.ne']; dsimp [A, J]; ring
  refine ⟨?_, expand, ep, ?_, ?_, ?_⟩
  · intro x y z k worker e; have p : 0 ≤ c * (e - k / c) ^ 2 / 2 := by positivity
    have diff : worker (k / c) - worker e=c * (e - k / c) ^ 2 / 2 := by
      dsimp [worker]; field_simp [effort.ne']; ring
    refine ⟨by linarith only [p, diff],⟨?_, ?_⟩⟩
    · intro eq; by_contra ne
      linarith only [eq, diff, mul_pos effort (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro rfl; rfl
  · apply (lt_div_iff₀ effort).2; dsimp [D] at slope
    nlinarith only [slope, mul_pos ep extra]
  · change 0 < J * (c * E) / A ↔ _
    rw [div_pos_iff_of_pos_right pa, mul_pos_iff_of_pos_right (mul_pos effort ep)]
    dsimp [J]; constructor <;> intro pos <;> linarith only [pos]
  · intro e y
    have eq : net E (Y E) - net e y=D * (e - E) ^ 2 / 2 + h * A * (y - Y e) ^ 2 / 2 := by
      dsimp [net]; rw [expand, expand, sub_self, zero_pow (by decide), mul_zero, add_zero]
      have regroup (q : ℝ) : c * q ^ 2 / 2 + h * (b ^ 2 * (c * q) ^ 2 / A) / 2=D * q ^ 2 / 2 := by
        dsimp [D]; ring
      linarith only [regroup E, regroup e, show v * E - v * e=D * E * (E - e) by rw [← slope]; ring]
    refine ⟨eq,⟨?_, ?_⟩⟩
    · intro same; have z : D * (e - E) ^ 2 + h * A * (y - Y e) ^ 2=0 := by linarith only [same, eq]
      obtain ⟨l, r⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg pd.le (sq_nonneg _))
        (mul_nonneg (mul_pos aversion pa).le (sq_nonneg _))).1 z
      have t := (mul_eq_zero.mp l).resolve_left pd.ne'
      have u := (mul_eq_zero.mp r).resolve_left (mul_pos aversion pa).ne'
      have ee : e=E := by nlinarith only [t]
      rw [ee] at u; exact ⟨ee, by nlinarith only [u]⟩
    · rintro ⟨rfl, rfl⟩; rfl

end MathlibExt.GameTheory.PeerIndexedEffort
