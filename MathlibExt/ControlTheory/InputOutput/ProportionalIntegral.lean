/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Stabilizing proportional and PI gains

For a strictly proper plant and a proper controller with nonzero denominators, the
cleared characteristic polynomial of negative feedback has the degree and leading
coefficient of the product of those denominators. For a first-order plant with a PI
controller and a second-order integrating plant with a proportional controller, the
coefficients give explicit strict stability conditions for the cleared polynomials.
For the integrating plant the discriminant distinguishes two distinct real roots,
a repeated real root, and two nonreal roots. These are roots before cancellation, not
necessarily poles of the reduced transfer function.

## References

* K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and
  Engineers*, 2nd ed., §§2.2–2.3, for the quadratic stability criterion (electronic p. 2-10)
  and the characteristic polynomial of the first-order PI loop (equation (2.26), p. 2-15).
-/

@[expose] public section

namespace ControlTheory

open Polynomial

/-- **Characteristic polynomial of negative feedback.** After clearing denominators in
`1 + P C`, this is the characteristic polynomial
for the plant `nP / dP` and controller `nC / dC` under unit negative feedback. -/
noncomputable def negativeFeedbackCharacteristic (nP dP nC dC : Polynomial ℝ) : Polynomial ℝ :=
  dP * dC + nP * nC

/-- **Strict Hurwitz condition for real polynomials.** All complex roots lie in the open
left half-plane. -/
def IsHurwitz (p : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, p.eval₂ Complex.ofRealHom z = 0 → z.re < 0

/-- **Degree of the closed-loop characteristic polynomial.** For a strictly proper plant
and a proper controller with `dC ≠ 0`, the cleared denominator is nonzero and retains the
degree and leading coefficient of `dP * dC`. No coprimality assumption is needed. -/
theorem negativeFeedbackCharacteristic_degree {nP dP nC dC : Polynomial ℝ}
    (hP : nP.degree < dP.degree) (hC : nC.degree ≤ dC.degree) (hdC : dC ≠ 0) :
    let a := negativeFeedbackCharacteristic nP dP nC dC
    a ≠ 0 ∧ a.degree = (dP * dC).degree ∧
      a.leadingCoeff = (dP * dC).leadingCoeff := by
  have hdP : dP ≠ 0 := by
    intro h
    simp [h] at hP
  have hd := mul_ne_zero hdP hdC
  have hdeg : (nP * nC).degree < (dP * dC).degree := by
    by_cases hnP : nP = 0
    · simpa only [hnP, zero_mul, degree_zero] using bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hd)
    by_cases hnC : nC = 0
    · simpa only [hnC, mul_zero, degree_zero] using bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hd)
    have hn := mul_ne_zero hnP hnC
    rw [degree_eq_natDegree hn, degree_eq_natDegree hd, natDegree_mul hnP hnC,
      natDegree_mul hdP hdC]
    rw [degree_eq_natDegree hnP, degree_eq_natDegree hdP] at hP
    rw [degree_eq_natDegree hnC, degree_eq_natDegree hdC] at hC
    have hp : nP.natDegree < dP.natDegree := WithBot.coe_lt_coe.mp hP
    have hc : nC.natDegree ≤ dC.natDegree := WithBot.coe_le_coe.mp hC
    exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_of_lt_of_le hp hc)
  change dP * dC + nP * nC ≠ 0 ∧
    (dP * dC + nP * nC).degree = (dP * dC).degree ∧
    (dP * dC + nP * nC).leadingCoeff = (dP * dC).leadingCoeff
  have he := degree_add_eq_left_of_degree_lt hdeg
  refine ⟨?_, he, leadingCoeff_add_of_degree_lt' hdeg⟩
  exact degree_ne_bot.mp (he ▸ degree_ne_bot.mpr hd)

/-- **Monic feedback quadratic.** The linear coefficient is `a` and the constant term is `c`. -/
noncomputable def feedbackQuadratic (a c : ℝ) : Polynomial ℝ := X ^ 2 + C a * X + C c

private theorem eval₂_feedbackQuadratic (a c : ℝ) (z : ℂ) :
    (feedbackQuadratic a c).eval₂ Complex.ofRealHom z = z ^ 2 + (a : ℂ) * z + c := by
  simp [feedbackQuadratic]

open scoped ComplexOrder in
private theorem sqrt_ofReal_of_nonneg {d : ℝ} (hd : 0 ≤ d) :
    Complex.sqrt (d : ℂ) = (Real.sqrt d : ℂ) := by
  rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hd), Complex.ofReal_re]

open scoped ComplexOrder in
private theorem sqrt_ofReal_of_neg {d : ℝ} (hd : d < 0) :
    Complex.sqrt (d : ℂ) = Complex.I * (Real.sqrt (-d) : ℂ) := by
  have h : (0 : ℂ) ≤ ((-d : ℝ) : ℂ) := Complex.zero_le_real.mpr (neg_nonneg.mpr hd.le)
  simpa only [Complex.ofReal_neg, neg_neg, ← Complex.ofReal_neg,
    sqrt_ofReal_of_nonneg (neg_nonneg.mpr hd.le)] using Complex.sqrt_neg_of_nonneg h

/-- **Roots of the feedback quadratic.** The roots are exactly the two values given by
the quadratic formula with the principal complex square root. They may coincide. -/
theorem feedbackQuadratic_root_iff (a c : ℝ) (z : ℂ) :
    (feedbackQuadratic a c).eval₂ Complex.ofRealHom z = 0 ↔
      z = (-(a : ℂ) + Complex.sqrt ((a ^ 2 - 4 * c : ℝ) : ℂ)) / 2 ∨
      z = (-(a : ℂ) - Complex.sqrt ((a ^ 2 - 4 * c : ℝ) : ℂ)) / 2 := by
  let s := Complex.sqrt ((a ^ 2 - 4 * c : ℝ) : ℂ)
  have hsq : s ^ 2 = ((a ^ 2 - 4 * c : ℝ) : ℂ) := by simp [s, Complex.sqrt]
  have hs : discrim (1 : ℂ) (a : ℂ) (c : ℂ) = s * s := by
    rw [← sq, hsq]
    simp [discrim]
  rw [eval₂_feedbackQuadratic]
  simpa only [s, one_mul, mul_one, sq] using
    (quadratic_eq_zero_iff (a := (1 : ℂ)) one_ne_zero hs z)

private theorem feedbackQuadratic_hurwitz_iff (a c : ℝ) :
    IsHurwitz (feedbackQuadratic a c) ↔ 0 < a ∧ 0 < c := by
  let d : ℝ := a ^ 2 - 4 * c
  let u := (-(a : ℂ) + Complex.sqrt (d : ℂ)) / 2
  let v := (-(a : ℂ) - Complex.sqrt (d : ℂ)) / 2
  have hc : IsHurwitz (feedbackQuadratic a c) ↔ u.re < 0 ∧ v.re < 0 := by
    unfold IsHurwitz
    simp_rw [feedbackQuadratic_root_iff]
    exact ⟨fun h ↦ ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩,
      fun ⟨hu, hv⟩ z hz ↦ hz.elim (fun e ↦ e.symm ▸ hu) (fun e ↦ e.symm ▸ hv)⟩
  rw [hc]
  by_cases hd : 0 ≤ d
  · have hu : u.re = (-a + Real.sqrt d) / 2 := by
      dsimp only [u]
      rw [sqrt_ofReal_of_nonneg hd, ← Complex.ofReal_neg, ← Complex.ofReal_add]
      norm_cast
    have hv : v.re = (-a - Real.sqrt d) / 2 := by
      dsimp only [v]
      rw [sqrt_ofReal_of_nonneg hd, ← Complex.ofReal_neg, ← Complex.ofReal_sub]
      norm_cast
    have hsq : Real.sqrt d ^ 2 = a ^ 2 - 4 * c := Real.sq_sqrt hd
    have hnonneg := Real.sqrt_nonneg d
    rw [hu, hv]
    constructor
    · intro ⟨h, _⟩
      have hlt : Real.sqrt d < a := by linarith
      have hpos : 0 < (a - Real.sqrt d) * (a + Real.sqrt d) := by
        exact mul_pos (sub_pos.mpr hlt) (by linarith)
      exact ⟨by linarith, by nlinarith only [hsq, hpos]⟩
    · intro ⟨ha, hc⟩
      have hlt : Real.sqrt d < a := by
        by_contra! h
        have hnon : 0 ≤ (Real.sqrt d - a) * (Real.sqrt d + a) :=
          mul_nonneg (sub_nonneg.mpr h) (by positivity)
        nlinarith only [hsq, hnon, hc]
      exact ⟨by linarith, by linarith⟩
  · have hreal (s : ℝ) : ((-(a : ℂ) + Complex.I * (s : ℂ)) / 2).re = -a / 2 := by
      rw [show (2 : ℂ) = (↑(2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
      simp [Complex.mul_re]
    have hu : u.re = -a / 2 := by
      simpa only [u, sqrt_ofReal_of_neg (lt_of_not_ge hd)] using hreal (Real.sqrt (-d))
    have hv : v.re = -a / 2 := by
      simpa only [v, sqrt_ofReal_of_neg (lt_of_not_ge hd), Complex.ofReal_neg, mul_neg,
        sub_eq_add_neg] using hreal (-Real.sqrt (-d))
    rw [hu, hv]
    change ¬ 0 ≤ a ^ 2 - 4 * c at hd
    have hc : 0 < c := by nlinarith [sq_nonneg a]
    simp [hc, div_neg_iff]

/-- **PI feedback stability for a first-order plant.** For `b > 0`, the plant `b / (s + a)`
with PI controller `kp + ki / s` has cleared polynomial `s² + (a + b * kp) s + b * ki`.
It is Hurwitz exactly when `a + b * kp` and `ki` are positive. The polynomial conclusion
also holds for `ki = 0`. -/
theorem firstOrder_pi_characteristic (a b kp ki : ℝ) (hb : 0 < b) :
    let p := negativeFeedbackCharacteristic (C b) (X + C a) (C kp * X + C ki) X
    p = feedbackQuadratic (a + b * kp) (b * ki) ∧
      (IsHurwitz p ↔ 0 < a + b * kp ∧ 0 < ki) := by
  dsimp only
  have h : negativeFeedbackCharacteristic (C b) (X + C a) (C kp * X + C ki) X =
      feedbackQuadratic (a + b * kp) (b * ki) := by
    simp only [negativeFeedbackCharacteristic, feedbackQuadratic, C_add, C_mul]
    ring
  rw [h, feedbackQuadratic_hurwitz_iff, mul_pos_iff_of_pos_left hb]
  simp

/-- **Proportional feedback stability for an integrating plant.** With `a > 0` and `b > 0`,
the plant `b / (s * (s + a))` in negative feedback with gain `k` has cleared polynomial
`s² + a s + b * k`, which is Hurwitz exactly when `k` is positive. This excludes the
marginal case `k = 0`. -/
theorem integrating_proportional_characteristic (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let p := negativeFeedbackCharacteristic (C b) (X * (X + C a)) (C k) 1
    p = feedbackQuadratic a (b * k) ∧ (IsHurwitz p ↔ 0 < k) := by
  dsimp only
  have h : negativeFeedbackCharacteristic (C b) (X * (X + C a)) (C k) 1 =
      feedbackQuadratic a (b * k) := by
    simp only [negativeFeedbackCharacteristic, feedbackQuadratic, C_mul]
    ring
  rw [h, feedbackQuadratic_hurwitz_iff, mul_pos_iff_of_pos_left hb]
  simp [ha]

/-- **Roots of the cleared polynomial for the proportional integrating loop.** With `b > 0`,
the roots before cancellation are the quadratic-formula roots for discriminant
`a² - 4 * b * k`. Below the critical gain `a² / (4 * b)` they are distinct and real. At
that gain the polynomial is the square of the linear factor at `-a / 2`; above it the
roots have real part `-a / 2` and opposite nonzero imaginary parts. For example, at
`a = b = 1` and `k = 0` the cleared polynomial is `s(s + 1)`, but the reduced transfer
function is identically zero and has no poles. -/
theorem integrating_proportional_root_locus (a b k : ℝ) (hb : 0 < b) :
    let d : ℝ := a ^ 2 - 4 * b * k
    let u := (-(a : ℂ) + Complex.sqrt (d : ℂ)) / 2
    let v := (-(a : ℂ) - Complex.sqrt (d : ℂ)) / 2
    (∀ z : ℂ, (feedbackQuadratic a (b * k)).eval₂ Complex.ofRealHom z = 0 ↔ z = u ∨ z = v) ∧
    (k < a ^ 2 / (4 * b) → u ≠ v ∧ u.im = 0 ∧ v.im = 0) ∧
    (k = a ^ 2 / (4 * b) → u = ↑(-a / 2) ∧ v = ↑(-a / 2) ∧
      feedbackQuadratic a (b * k) = (X - C (-a / 2)) ^ 2) ∧
    (a ^ 2 / (4 * b) < k → u.re = -a / 2 ∧ v.re = -a / 2 ∧ 0 < u.im ∧ v.im = -u.im) := by
  dsimp only
  have hb4 : 0 < 4 * b := by positivity
  refine ⟨fun z ↦ ?_, ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using feedbackQuadratic_root_iff a (b * k) z
  · intro hk
    have hd : 0 < a ^ 2 - 4 * b * k := by
      have h := (lt_div_iff₀ hb4).mp hk
      linarith only [show k * (4 * b) = 4 * b * k by ring, h]
    have hs := Real.sqrt_pos.2 hd
    rw [sqrt_ofReal_of_nonneg hd.le]
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      show (2 : ℂ) = (↑(2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
      Complex.ofReal_im, and_true]
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re] at h'
    linarith
  · intro hk
    have h := (eq_div_iff hb4.ne').mp hk
    have hk' : a ^ 2 = 4 * b * k := by linear_combination -h
    have hd : a ^ 2 - 4 * b * k = 0 := sub_eq_zero.mpr hk'
    rw [hd, Complex.ofReal_zero, Complex.sqrt_zero, add_zero, sub_zero]
    refine ⟨by push_cast; ring, by push_cast; ring, ?_⟩
    have he : b * k = (-a / 2) ^ 2 := by nlinarith only [hk']
    rw [feedbackQuadratic, he, C_pow]
    have hlin : C a + C (-a / 2) + C (-a / 2) = (0 : Polynomial ℝ) := by
      rw [← C_add, ← C_add, show a + (-a / 2) + (-a / 2) = 0 by ring, C_0]
    calc
      X ^ 2 + C a * X + C (-a / 2) ^ 2 =
          (X - C (-a / 2)) ^ 2 + (C a + C (-a / 2) + C (-a / 2)) * X := by ring
      _ = _ := by rw [hlin, zero_mul, add_zero]
  · intro hk
    have hd : a ^ 2 - 4 * b * k < 0 := by
      have h := (div_lt_iff₀ hb4).mp hk
      linarith only [show k * (4 * b) = 4 * b * k by ring, h]
    have hs := Real.sqrt_pos.2 (neg_pos.mpr hd)
    rw [sqrt_ofReal_of_neg hd]
    rw [show (2 : ℂ) = (↑(2 : ℝ) : ℂ) by norm_num]
    simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, neg_zero, add_zero, sub_zero, zero_sub, zero_add, neg_div,
      and_true, true_and]
    positivity

end ControlTheory
