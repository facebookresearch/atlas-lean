/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Proper scores that steer a report when the forecast changes its outcome law -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OutcomeShiftForecast

/-- **Outcome-dependent adjustment of a quadratic forecast score.** A success with
report $x$ pays $2x-x^2+t$ and failure pays $-x^2$. Thus $t$ is an additive adjustment
on the realized outcome, independent of the report. At fixed event probability $p$
let the forecaster evaluate both outcomes in expectation. Under feedback the event
probability itself will be $a+bx$ instead of a fixed input.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, gives a quadratic
scoring rule. The success payment and feedback experiment are defined here. -/
def payment (p x t : ℝ) := p * (2 * x - x ^ 2 + t) + (1 - p) * (-x ^ 2)

/-- **Scores indistinguishable at fixed laws can induce any chosen report under feedback.**
Assume $0<b<1/2$ and $0<a<1-b$, so every unit-interval report produces an interior
event probability. Write $K=1-2b$. Every success adjustment preserves all
report comparisons at a fixed law. When the report changes the event law, however,
the unique optimum is $(a+bt/2)/K$ clipped to $[0,1]$. Each desired report $y∈[0,1]$
is obtained at $t=2(Ky-a)/b$. The only self-calibrating report is $q=a/(1-b)$, and
only $t=-2q$ induces it. In particular the unadjusted score selects a strictly higher
report than $q$ even though both scores are proper for every fixed event law.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, concerns report
incentives for fixed probabilities. The steering and calibration results are proved here. -/
theorem steer (a b : ℝ) (slope : b ∈ Set.Ioo 0 (1 / 2)) (base : a ∈ Set.Ioo 0 (1 - b)) :
    let I := Set.Icc (0 : ℝ) 1; let K := 1 - 2 * b; let prob := fun x => a + b * x
    let q := a / (1 - b); let tval := fun y => 2 * (K * y - a) / b
    let raw := fun t : ℝ => (a + b * t / 2) / K; let opt := fun t => max 0 (min 1 (raw t))
    let best := fun t x => x ∈ I ∧ ∀ z ∈ I, payment (prob z) z t ≤ payment (prob x) x t
    (∀ p x y t : ℝ, payment p y t - payment p x t=payment p y 0 - payment p x 0) ∧
      (∀ x ∈ I, prob x ∈ Set.Ioo 0 1) ∧ (∀ t x, best t x ↔ x=opt t) ∧
      (∀ y ∈ I, best (tval y) y) ∧ (∀ y ∈ I, prob y=y ↔ y=q) ∧
      (∀ t, best t q ↔ t= -2 * q) ∧ q<opt 0 := by
  intro I K prob q tval raw opt best
  have bp := slope.1; have kp : 0<K := by dsimp [K]; linarith only [slope.2]
  have den : 0<1 - b := by linarith only [slope.2]
  have qi : q ∈ Set.Ioo 0 1 := ⟨div_pos base.1 den, (div_lt_one den).2 base.2⟩
  have id : q * (1 - b)=a := div_mul_cancel₀ _ den.ne'
  have f t : raw t * K=a + b * t / 2 := div_mul_cancel₀ _ kp.ne'
  have oi t : opt t ∈ I := ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  have gap t x z : payment (prob x) x t - payment (prob z) z t=
      K * (x - z) * (2 * raw t - x - z) := by
    dsimp [payment, prob, K] at *; linear_combination -2 * (x - z) * f t
  have strict t z (box : z ∈ I) (ne : z≠opt t) :
      payment (prob z) z t<payment (prob (opt t)) (opt t) t := by
    have g := gap t (opt t) z
    rcases le_total (raw t) 0 with l|l
    · have e : opt t=0 := max_eq_left ((min_le_right ..).trans l)
      rw [e] at g ne ⊢; have zp := lt_of_le_of_ne box.1 (Ne.symm ne)
      nlinarith only [g, mul_pos kp (mul_pos zp (show 0<z - 2 * raw t by linarith))]
    · rcases le_total (raw t) 1 with u|u
      · have e : opt t=raw t := by dsimp [opt]; rw [min_eq_right u, max_eq_right l]
        rw [e] at g ne ⊢; nlinarith only [g, mul_pos kp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · have e : opt t=1 := by dsimp [opt]; rw [min_eq_left u, max_eq_right zero_le_one]
        rw [e] at g ne ⊢; have less := lt_of_le_of_ne box.2 ne
        nlinarith only [g, mul_pos kp (mul_pos (sub_pos.mpr less)
          (show 0<2 * raw t - 1 - z by linarith))]
  have rule t x : best t x ↔ x=opt t := by
    constructor
    · intro h; by_contra ne; exact (strict _ _ h.1 ne).not_ge (h.2 _ (oi _))
    · rintro rfl; refine ⟨oi _, ?_⟩; intro z hz
      exact (eq_or_ne z _).elim (fun e => e ▸ le_rfl) (fun ne => (strict _ _ hz ne).le)
  have hit y : raw (tval y)=y := by dsimp [raw, tval]; field_simp; ring
  refine ⟨?_, ?_, rule, ?_, ?_, ?_, ?_⟩
  · intro p x y t; dsimp [payment]; ring
  · intro x hx; dsimp [prob]; exact ⟨by linarith only [base.1, mul_nonneg bp.le hx.1],
      by linarith only [base.2, mul_le_mul_of_nonneg_left hx.2 bp.le]⟩
  · intro y hy; rw [rule]; dsimp only [opt]; rw [hit, min_eq_right hy.2, max_eq_right hy.1]
  · intro y _; dsimp [prob]; constructor
    · intro e; apply mul_right_cancel₀ den.ne'; linarith only [e, id]
    · rintro rfl; linarith only [id]
  · intro t; rw [rule]; have tmp : q=opt t ↔ q=raw t := by dsimp [opt]; grind [qi.1, qi.2]
    rw [tmp]; constructor
    · intro eq; have eq' := f t; rw [← eq] at eq'; dsimp [K] at eq'
      apply mul_left_cancel₀ bp.ne'; linarith only [id, eq']
    · rintro rfl; apply mul_right_cancel₀ kp.ne'; rw [f]; dsimp [K]; linarith only [id]
  · have bigger : q<raw 0 := by
      apply lt_of_mul_lt_mul_right (a := K) _ kp.le; rw [f]; dsimp [K]
      nlinarith only [id, mul_pos qi.1 bp]
    dsimp [opt]; grind [qi.1, qi.2]

end MathlibExt.GameTheory.OutcomeShiftForecast
