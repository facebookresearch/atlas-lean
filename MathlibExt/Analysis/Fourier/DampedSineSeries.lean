/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A smooth sum of exponentially damped sine waves

Taking imaginary parts of a complex geometric series gives a closed form with a denominator that
is nowhere zero. This proves smoothness without differentiating an infinite series term by term.
-/

public section

open scoped ContDiff

namespace Real

private theorem damped_ratio_norm (r x : ℝ) : ‖(r : ℂ) * Complex.exp (x * Complex.I)‖ = |r| := by
  simp [Complex.norm_exp, Real.norm_eq_abs]

/-- **Sum of the geometrically weighted sine series.**
For real $r$ with $|r|<1$, the series with terms $r^n\sin(nx)$ for $n\ge0$ sums to the imaginary
part of $(1-r e^{ix})^{-1}$. The zeroth term is zero.

Source: Smoothness for weights $e^{-n}$ is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.8, Exercise 11.8.10,
p. 207. The general weights and the sum formula are derived here. -/
theorem hasSum_geometric_sine {r : ℝ} (hr : |r| < 1) (x : ℝ) :
    HasSum (fun n : ℕ => r ^ n * sin (n * x))
      ((1 - (r : ℂ) * Complex.exp (x * Complex.I))⁻¹).im := by
  have hnorm := (damped_ratio_norm r x).trans_lt hr
  have hs := Complex.hasSum_im (hasSum_geometric_of_norm_lt_one hnorm)
  convert hs using 1
  funext n
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  simp [Complex.exp_im]

/-- **The exponentially damped sine series converges to a smooth function.**
There is an infinitely differentiable function $f:\mathbb R\to\mathbb R$ such that, for every
real $x$, the series $\sum_{n=1}^{\infty} e^{-n}\sin(nx)$ converges to $f(x)$.

Source: Posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.8, Exercise 11.8.10,
p. 207. -/
theorem exists_smooth_exp_damped_sine_sum : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ x : ℝ,
    HasSum (fun n : ℕ => exp (-(n + 1 : ℝ)) * sin ((n + 1 : ℝ) * x)) (f x) := by
  let r := exp (-1)
  have hr : |r| < 1 := by rw [abs_of_pos (exp_pos _), exp_lt_one_iff]; norm_num
  let q (x : ℝ) := (r : ℂ) * Complex.exp (x * Complex.I)
  have hq : ContDiff ℝ ∞ q := by
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hn (x : ℝ) : 1 - q x ≠ 0 := by
    intro he
    have hlt : ‖q x‖ < 1 := (damped_ratio_norm r x).trans_lt hr
    rw [← sub_eq_zero.mp he, norm_one] at hlt
    exact hlt.false
  refine ⟨fun x => ((1 - q x)⁻¹).im,
    Complex.imCLM.contDiff.comp ((contDiff_const.sub hq).inv hn), ?_⟩
  intro x
  have hs : HasSum (fun n : ℕ => r ^ (n + 1) * sin (((n + 1 : ℕ) : ℝ) * x)) ((1 - q x)⁻¹).im :=
    (hasSum_nat_add_iff (f := fun n : ℕ => r ^ n * sin (n * x)) (g := ((1 - q x)⁻¹).im) 1).mpr
      (by simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sin_zero, mul_zero, add_zero,
        q] using hasSum_geometric_sine hr x)
  convert hs using 1
  funext n
  simp [r, ← exp_nat_mul]

end Real
