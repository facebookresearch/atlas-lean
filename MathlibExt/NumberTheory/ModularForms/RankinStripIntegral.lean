/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Rankin's integral over the strip

For $q$-series $f = \sum_{n \ge 1} a_n q^n$ and $g = \sum_{n \ge 1} b_n q^n$, $q = e^{2\pi i z}$,
converging absolutely on the upper half-plane (`MetaMathlibExt.qSeries`):

* `MetaMathlibExt.integral_qSeries_mul_conj`: Parseval's identity at a fixed height `y`,
  `∫₀¹ f(x + iy) conj(g(x + iy)) dx = ∑ aₙ conj(bₙ) e^{-4πny}`;
* `MetaMathlibExt.lintegral_strip_norm_sq_qSeries`: for `r > 0`, the integral of `|f|² y^{r-1}` over
  the strip, in `[0, ∞]`, is `∑ |aₙ|² Γ(r) (4πn)^{-r}`;
* `MetaMathlibExt.integral_strip_qSeries_mul_conj`: for `Re(w) > 0`, the integral of `f ḡ y^{w-1}`
  over the strip is `(4π)^{-w} Γ(w) ∑ aₙ conj(bₙ) n^{-w}`, when the integrals of `|f|² y^{Re(w)-1}`
  and `|g|² y^{Re(w)-1}` over the strip are finite;
* `MetaMathlibExt.rankin_integral_strip`: the two identities with the weight `y^{s+k} dx dy / y²`.

## References

* H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture 21
  (notes by B. Mirza).
-/

@[expose] public section

set_option autoImplicit false

open Complex MeasureTheory Set
open scoped Real

namespace MetaMathlibExt

/-- The $q$-series $\sum_{n \ge 0} a_n e^{2\pi i n z}$ of a sequence $a$ of complex numbers, as a
`tsum`. -/
noncomputable def qSeries (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, a n * cexp (2 * π * I * n * z)

/-- $|a_n e^{2\pi i n (x + iy)}| = |a_n| e^{-2\pi n y}$. -/
theorem norm_qTerm (a : ℕ → ℂ) (n : ℕ) (x y : ℝ) :
    ‖a n * cexp (2 * π * I * n * (x + y * I))‖ = ‖a n‖ * Real.exp (-(2 * π * n * y)) := by
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, add_re, add_im, natCast_re,
    natCast_im, re_ofNat, im_ofNat]
  ring

/-- The product of a term of one $q$-series and the conjugate of a term of another:
$$a_m e^{2\pi i m z} \overline{b_n e^{2\pi i n z}} =
a_m \overline{b_n} e^{-2\pi (m + n) y} e^{2\pi i (m - n) x}$$
for $z = x + iy$. -/
theorem qTerm_mul_conj (a b : ℕ → ℂ) (m n : ℕ) (x y : ℝ) :
    a m * cexp (2 * π * I * m * (x + y * I)) *
        (starRingEnd ℂ) (b n * cexp (2 * π * I * n * (x + y * I))) =
      a m * (starRingEnd ℂ) (b n) * Real.exp (-(2 * π * (m + n) * y)) *
        cexp (2 * π * I * (((m : ℤ) - n : ℤ) : ℂ) * x) := by
  rw [map_mul, ← Complex.exp_conj, Complex.ofReal_exp]
  calc a m * cexp (2 * π * I * m * (x + y * I)) *
        ((starRingEnd ℂ) (b n) * cexp ((starRingEnd ℂ) (2 * π * I * n * (x + y * I))))
      = a m * (starRingEnd ℂ) (b n) * (cexp (2 * π * I * m * (x + y * I)) *
          cexp ((starRingEnd ℂ) (2 * π * I * n * (x + y * I)))) := by ring
    _ = a m * (starRingEnd ℂ) (b n) * (cexp (((-(2 * π * (m + n) * y) : ℝ) : ℂ)) *
          cexp (2 * π * I * (((m : ℤ) - n : ℤ) : ℂ) * x)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 2
        apply Complex.ext <;> simp <;> ring_nf
    _ = _ := by ring

/-- $\int_0^1 e^{2\pi i j x}\, dx$ is $1$ for $j = 0$ and $0$ for every other integer $j$. -/
theorem integral_exp_two_pi_I_int (j : ℤ) :
    ∫ x in (0 : ℝ)..1, cexp (2 * π * I * (j : ℂ) * x) = if j = 0 then 1 else 0 := by
  split_ifs with hj
  · subst hj; simp
  · have hc : (2 * π * I * (j : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero, hj]
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (2 * π * I * (j : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [ofReal_one, mul_one, show 2 * π * I * (j : ℂ) = j * (2 * π * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I j
    rw [h1]
    simp

/-- If $\sum_n |a_n| e^{-2\pi n y}$ converges, the $q$-series converges absolutely on the line
$\operatorname{Im} z = y$. -/
theorem summable_norm_qTerm (a : ℕ → ℂ) {y : ℝ}
    (ha : Summable fun n : ℕ => ‖a n‖ * Real.exp (-(2 * π * n * y))) (x : ℝ) :
    Summable fun n : ℕ => ‖a n * cexp (2 * π * I * n * (x + y * I))‖ :=
  ha.congr fun n => (norm_qTerm a n x y).symm

/-- **Parseval's identity at a fixed height.** If $\sum_n |a_n| e^{-2\pi n y}$ and
$\sum_n |b_n| e^{-2\pi n y}$ converge, then for $f = \sum a_n q^n$ and $g = \sum b_n q^n$,
$$\int_0^1 f(x + iy)\, \overline{g(x + iy)}\, dx = \sum_n a_n \overline{b_n}\, e^{-4\pi n y}.$$ -/
theorem integral_qSeries_mul_conj (a b : ℕ → ℂ) {y : ℝ}
    (ha : Summable fun n : ℕ => ‖a n‖ * Real.exp (-(2 * π * n * y)))
    (hb : Summable fun n : ℕ => ‖b n‖ * Real.exp (-(2 * π * n * y))) :
    ∫ x in (0 : ℝ)..1, qSeries a (x + y * I) * (starRingEnd ℂ) (qSeries b (x + y * I)) =
      ∑' n : ℕ, a n * (starRingEnd ℂ) (b n) * Real.exp (-(4 * π * n * y)) := by
  set F : ℕ × ℕ → ℝ → ℂ := fun p x =>
    a p.1 * (starRingEnd ℂ) (b p.2) * Real.exp (-(2 * π * (p.1 + p.2) * y)) *
      cexp (2 * π * I * (((p.1 : ℤ) - p.2 : ℤ) : ℂ) * x) with hF
  have hprod : ∀ x : ℝ, qSeries a (x + y * I) * (starRingEnd ℂ) (qSeries b (x + y * I)) =
      ∑' p : ℕ × ℕ, F p x := by
    intro x
    rw [qSeries, qSeries, Complex.conj_tsum, tsum_mul_tsum_of_summable_norm
      (summable_norm_qTerm a ha x)]
    · refine tsum_congr fun p => ?_
      rw [hF]
      exact qTerm_mul_conj a b p.1 p.2 x y
    · refine ((summable_norm_qTerm b hb x)).congr fun n => ?_
      rw [Complex.norm_conj]
  have hnormF : ∀ p x, ‖F p x‖ = ‖a p.1‖ * Real.exp (-(2 * π * p.1 * y)) *
      (‖b p.2‖ * Real.exp (-(2 * π * p.2 * y))) := by
    intro p x
    rw [hF]
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    rw [show 2 * π * I * (((p.1 : ℤ) - p.2 : ℤ) : ℂ) * (x : ℂ) =
      (((2 * π * (((p.1 : ℤ) - p.2 : ℤ) : ℝ) * x) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [show -(2 * π * ((p.1 : ℝ) + p.2) * y) = -(2 * π * p.1 * y) + -(2 * π * p.2 * y) by ring,
      Real.exp_add]
    ring
  have hsumF : Summable fun p : ℕ × ℕ => ‖a p.1‖ * Real.exp (-(2 * π * p.1 * y)) *
      (‖b p.2‖ * Real.exp (-(2 * π * p.2 * y))) := by
    have := summable_mul_of_summable_norm
      (f := fun n : ℕ => ((‖a n‖ * Real.exp (-(2 * π * n * y)) : ℝ)))
      (g := fun n : ℕ => ((‖b n‖ * Real.exp (-(2 * π * n * y)) : ℝ)))
      (ha.norm.congr fun n => by simp)
      (hb.norm.congr fun n => by simp)
    exact this
  rw [intervalIntegral.integral_of_le zero_le_one]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun x _ => hprod x)]
  rw [← integral_tsum_of_summable_integral_norm]
  · have hinj : Function.Injective (fun n : ℕ => (n, n)) := fun m n h => (Prod.mk.inj h).1
    rw [← hinj.tsum_eq]
    · refine tsum_congr fun n => ?_
      rw [← intervalIntegral.integral_of_le zero_le_one, hF]
      simp only
      rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
      simp only [sub_self, ↓reduceIte, mul_one]
      congr 2
      ring_nf
    · intro p hp
      by_contra hne
      apply hp
      have hp' : p.1 ≠ p.2 := fun h => hne ⟨p.1, Prod.ext rfl h⟩
      change ∫ x in Ioc (0 : ℝ) 1, F p x = 0
      rw [← intervalIntegral.integral_of_le zero_le_one, hF]
      simp only
      rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
      simp [sub_eq_zero, hp']
  · intro p
    rw [hF]
    exact (Continuous.integrableOn_Ioc (by fun_prop))
  · refine hsumF.congr fun p => ?_
    simp only [hnormF]
    rw [integral_const]
    simp

/-- The $q$-series is continuous along a horizontal line on which it converges absolutely. -/
theorem continuous_qSeries_horizontal (a : ℕ → ℂ) {y : ℝ}
    (ha : Summable fun n : ℕ => ‖a n‖ * Real.exp (-(2 * π * n * y))) :
    Continuous fun x : ℝ => qSeries a (x + y * I) :=
  continuous_tsum (fun n => by fun_prop) ha fun n x => (norm_qTerm a n x y).le

/- For `r > 0` and `c > 0`, `t^(r - 1) e^(-c t)` is integrable on `(0, ∞)`. -/
private theorem integrableOn_rpow_mul_exp_neg_mul {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ (r - 1) * Real.exp (-(c * t))) (Ioi 0) := by
  by_contra h
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi hr hc
  rw [integral_undef h] at h1
  have : 0 < (1 / c) ^ r * Real.Gamma r :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos hr)
  linarith

/- The squares of a summable sequence of nonnegative reals are summable. -/
private theorem summable_sq_of_summable_nonneg {u : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n) (hu : Summable u) :
    Summable fun n => u n ^ 2 :=
  (hu.mul_left (∑' n, u n)).of_nonneg_of_le (fun n => sq_nonneg _) fun n => by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hu.le_tsum n fun m _ => hu0 m) (hu0 n)

/-- Fix a real height $y$ at which $\sum_n |a_n| e^{-2\pi n y}$ converges, and let
$f = $ `qSeries a`. Then, the case $g = f$ of Parseval's identity,
$$\int_0^1 |f(x + iy)|^2\, dx = \sum_n |a_n|^2 e^{-4\pi n y}.$$ -/
theorem integral_norm_sq_qSeries (a : ℕ → ℂ) {y : ℝ}
    (ha : Summable fun n : ℕ => ‖a n‖ * Real.exp (-(2 * π * n * y))) :
    ∫ x in Ioc (0 : ℝ) 1, ‖qSeries a (x + y * I)‖ ^ 2 =
      ∑' n : ℕ, ‖a n‖ ^ 2 * Real.exp (-(4 * π * n * y)) := by
  have h := integral_qSeries_mul_conj a a ha ha
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  have h2 : ∀ x : ℝ, qSeries a (x + y * I) * (starRingEnd ℂ) (qSeries a (x + y * I)) =
      ((‖qSeries a (x + y * I)‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : ∀ n : ℕ, a n * (starRingEnd ℂ) (a n) * (Real.exp (-(4 * π * n * y)) : ℂ) =
      ((‖a n‖ ^ 2 * Real.exp (-(4 * π * n * y)) : ℝ) : ℂ) := by
    intro n
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  simp only [h2, h3] at h
  rw [integral_complex_ofReal, ← Complex.ofReal_tsum] at h
  exact_mod_cast h

/-- **Rankin's integral over the strip, for $|f|^2$.** For $f = \sum_{n \ge 1} a_n q^n$ absolutely
convergent on $\operatorname{Im} z > 0$ and $r > 0$, in $[0, \infty]$,
$$\int_0^\infty \int_0^1 |f(x + iy)|^2\, y^{r - 1}\, dx\, dy = \sum_{n} |a_n|^2\, \Gamma(r)\, (4\pi
n)^{-r}.$$
By Parseval's identity at each height and Tonelli's theorem, with Euler's integral
$\int_0^\infty y^{r - 1} e^{-4\pi n y}\, dy = \Gamma(r) (4\pi n)^{-r}$. -/
theorem lintegral_strip_norm_sq_qSeries (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (ha : ∀ y : ℝ, 0 < y → Summable fun n : ℕ => ‖a n‖ * Real.exp (-(2 * π * n * y)))
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖qSeries a (x + y * I)‖ ^ 2 * y ^ (r - 1)) =
      ∑' n : ℕ, ENNReal.ofReal (‖a n‖ ^ 2 * (Real.Gamma r * (4 * π * n) ^ (-r))) := by
  have hsq : ∀ y : ℝ, 0 < y →
      Summable fun n : ℕ => ‖a n‖ ^ 2 * Real.exp (-(4 * π * n * y)) := by
    intro y hy
    refine (summable_sq_of_summable_nonneg (fun n => mul_nonneg (norm_nonneg _)
      (Real.exp_pos _).le) (ha y hy)).congr fun n => ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hinner : ∀ y ∈ Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (‖qSeries a (x + y * I)‖ ^ 2 * y ^ (r - 1)) =
      ∑' n : ℕ, ENNReal.ofReal (‖a n‖ ^ 2 * Real.exp (-(4 * π * n * y)) * y ^ (r - 1)) := by
    intro y hy
    have hy : 0 < y := hy
    have hcont := continuous_qSeries_horizontal a (ha y hy)
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_mul_const, integral_norm_sq_qSeries a (ha y hy), ← tsum_mul_right,
        ENNReal.ofReal_tsum_of_nonneg]
      · exact fun n => mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
          (Real.rpow_nonneg hy.le _)
      · exact (hsq y hy).mul_right _
    · exact ((hcont.norm.pow 2).mul continuous_const).integrableOn_Ioc
    · exact Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg hy.le _)
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_tsum]
  · refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha0]
    have hc : 0 < 4 * π * n := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi hr hc
      calc ∫ y in Ioi (0 : ℝ), ‖a n‖ ^ 2 * Real.exp (-(4 * π * n * y)) * y ^ (r - 1)
          = ‖a n‖ ^ 2 * ∫ y in Ioi (0 : ℝ), y ^ (r - 1) * Real.exp (-(4 * π * n * y)) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
            ring
        _ = _ := by
            rw [hI, Real.rpow_neg hc.le, one_div, Real.inv_rpow hc.le]
            ring
    · have hI2 : IntegrableOn (fun y : ℝ => ‖a n‖ ^ 2 * (y ^ (r - 1) * Real.exp (-(4 * π * n * y))))
          (Ioi 0) := (integrableOn_rpow_mul_exp_neg_mul hr hc).const_mul (‖a n‖ ^ 2)
      refine IntegrableOn.congr_fun hI2 (fun y _ => ?_) measurableSet_Ioi
      ring
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (Real.rpow_nonneg (le_of_lt hy) _)
  · intro n
    exact (by fun_prop : Measurable fun y : ℝ =>
      ENNReal.ofReal (‖a n‖ ^ 2 * Real.exp (-(4 * π * n * y)) * y ^ (r - 1))).aemeasurable

/- A sequence of nonnegative reals whose `ENNReal` sum is finite is summable. -/
private theorem summable_of_tsum_ofReal_ne_top {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (h : ∑' n, ENNReal.ofReal (g n) ≠ ⊤) : Summable g := by
  have h' : Summable fun n => (g n).toNNReal := ENNReal.tsum_coe_ne_top_iff_summable.1 h
  exact (NNReal.summable_coe.2 h').congr fun n => Real.coe_toNNReal _ (hg n)

/-- **Rankin's integral over the strip, for two $q$-series.** Let $f = \sum_{n \ge 1} a_n q^n$ and
$g = \sum_{n \ge 1} b_n q^n$ converge absolutely on $\operatorname{Im} z > 0$, and let
$w \in \mathbb{C}$ with $\operatorname{Re} w > 0$ be such that $|f|^2 y^{\operatorname{Re} w - 1}$
and $|g|^2 y^{\operatorname{Re} w - 1}$ have finite integrals over the strip $0 < x \le 1$, $y > 0$.
Then $\sum_n a_n \overline{b_n} n^{-w}$ converges absolutely and
$$\int_0^\infty \left(\int_0^1 f(x + iy)\, \overline{g(x + iy)}\, dx\right) y^{w - 1}\, dy =
(4\pi)^{-w}\, \Gamma(w) \sum_n a_n \overline{b_n}\, n^{-w}.$$
The absolute convergence comes from $|a_n b_n| \le (|a_n|^2 + |b_n|^2)/2$ and the identity for
$|f|^2$ and $|g|^2$; the identity, from Parseval's identity at each height and the interchange of
the sum and the integral over $y$. -/
theorem integral_strip_qSeries_mul_conj (a b : ℕ → ℂ) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : ∀ y : ℝ, 0 < y → Summable fun n : ℕ => ‖a n‖ * Real.exp (-(2 * π * n * y)))
    (hb : ∀ y : ℝ, 0 < y → Summable fun n : ℕ => ‖b n‖ * Real.exp (-(2 * π * n * y)))
    {w : ℂ} (hw : 0 < w.re)
    (hfa : ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖qSeries a (x + y * I)‖ ^ 2 * y ^ (w.re - 1)) ≠ ⊤)
    (hfb : ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖qSeries b (x + y * I)‖ ^ 2 * y ^ (w.re - 1)) ≠ ⊤) :
    Summable (fun n : ℕ => ‖a n * (starRingEnd ℂ) (b n) * (n : ℂ) ^ (-w)‖) ∧
    ∫ y in Ioi (0 : ℝ), (∫ x in (0 : ℝ)..1,
        qSeries a (x + y * I) * (starRingEnd ℂ) (qSeries b (x + y * I))) * (y : ℂ) ^ (w - 1) =
      (4 * π : ℂ) ^ (-w) * Complex.Gamma w *
        ∑' n : ℕ, a n * (starRingEnd ℂ) (b n) * (n : ℂ) ^ (-w) := by
  set σ := w.re with hσ
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hw
  -- the squared coefficients against `(4πn)^{-σ}` are summable
  have hA : Summable fun n : ℕ => ‖a n‖ ^ 2 * (4 * π * n) ^ (-σ) := by
    rw [lintegral_strip_norm_sq_qSeries a ha0 ha hw] at hfa
    have := (summable_of_tsum_ofReal_ne_top (fun n => mul_nonneg (sq_nonneg _)
      (mul_nonneg hG.le (Real.rpow_nonneg (by positivity) _))) hfa).mul_left (Real.Gamma σ)⁻¹
    refine this.congr fun n => ?_
    field_simp
  have hB : Summable fun n : ℕ => ‖b n‖ ^ 2 * (4 * π * n) ^ (-σ) := by
    rw [lintegral_strip_norm_sq_qSeries b hb0 hb hw] at hfb
    have := (summable_of_tsum_ofReal_ne_top (fun n => mul_nonneg (sq_nonneg _)
      (mul_nonneg hG.le (Real.rpow_nonneg (by positivity) _))) hfb).mul_left (Real.Gamma σ)⁻¹
    refine this.congr fun n => ?_
    field_simp
  have hC : Summable fun n : ℕ => ‖a n‖ * ‖b n‖ * (4 * π * n) ^ (-σ) := by
    refine ((hA.add hB).mul_left (1 / 2)).of_nonneg_of_le (fun n => mul_nonneg
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.rpow_nonneg (by positivity) _))
      fun n => ?_
    have h0 : 0 ≤ (4 * π * n : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
    have := two_mul_le_add_sq ‖a n‖ ‖b n‖
    nlinarith
  -- norms of the terms
  have hnorm : ∀ n : ℕ, ‖a n * (starRingEnd ℂ) (b n) * (n : ℂ) ^ (-w)‖ =
      (4 * π) ^ σ * (‖a n‖ * ‖b n‖ * (4 * π * n) ^ (-σ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha0]
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_natCast_cpow_of_pos hn, Complex.neg_re,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) (by positivity : (0 : ℝ) ≤ n)]
    have h1 : (4 * π : ℝ) ^ σ * (4 * π) ^ (-σ) = 1 := by
      rw [Real.rpow_neg (by positivity),
        mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))]
    calc ‖a n‖ * ‖b n‖ * (n : ℝ) ^ (-σ)
        = ‖a n‖ * ‖b n‖ * (n : ℝ) ^ (-σ) * ((4 * π : ℝ) ^ σ * (4 * π) ^ (-σ)) := by
          rw [h1, mul_one]
      _ = _ := by ring
  refine ⟨(hC.mul_left ((4 * π) ^ σ)).congr fun n => (hnorm n).symm, ?_⟩
  -- the integral
  set F : ℕ → ℝ → ℂ := fun n y =>
    a n * (starRingEnd ℂ) (b n) * ((y : ℂ) ^ (w - 1) * cexp (-((4 * π * n : ℝ) * (y : ℂ))))
    with hF
  have hinner : ∀ y ∈ Ioi (0 : ℝ), (∫ x in (0 : ℝ)..1,
      qSeries a (x + y * I) * (starRingEnd ℂ) (qSeries b (x + y * I))) * (y : ℂ) ^ (w - 1) =
      ∑' n, F n y := by
    intro y hy
    rw [integral_qSeries_mul_conj a b (ha y hy) (hb y hy), ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [hF]
    simp only
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  have hEuler : ∀ n : ℕ, 0 < n → ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (w - 1) *
      cexp (-((4 * π * n : ℝ) * (y : ℂ))) =
      (4 * π : ℂ) ^ (-w) * (n : ℂ) ^ (-w) * Complex.Gamma w := by
    intro n hn
    rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hw (by positivity)]
    congr 1
    rw [one_div, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne),
      ← Complex.cpow_neg, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    push_cast
    ring
  have hnormF : ∀ n : ℕ, 0 < n → ∀ y ∈ Ioi (0 : ℝ),
      ‖F n y‖ = ‖a n‖ * ‖b n‖ * (y ^ (σ - 1) * Real.exp (-((4 * π * n) * y))) := by
    intro n hn y hy
    rw [hF]
    simp only
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj,
      Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.sub_re, Complex.one_re,
      show -((4 * π * n : ℝ) * (y : ℂ)) = ((-((4 * π * n) * y) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    rw [hF]
    refine (Measurable.aestronglyMeasurable ?_)
    fun_prop
  have hint : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF, ha0]
    have hc : 0 < 4 * π * n := by positivity
    refine Integrable.mono' ((integrableOn_rpow_mul_exp_neg_mul hw hc).const_mul
      (‖a n‖ * ‖b n‖)) (hmeas n) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    rw [hnormF n hn y hy]
  have hintnorm : ∀ n : ℕ, ∫ y in Ioi (0 : ℝ), ‖F n y‖ =
      Real.Gamma σ * (‖a n‖ * ‖b n‖ * (4 * π * n) ^ (-σ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF, ha0]
    have hc : 0 < 4 * π * n := by positivity
    rw [setIntegral_congr_fun measurableSet_Ioi (hnormF n hn), integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hw hc, Real.rpow_neg hc.le, one_div,
      Real.inv_rpow hc.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner,
    ← integral_tsum_of_summable_integral_norm hint
      ((hC.mul_left (Real.Gamma σ)).congr fun n => (hintnorm n).symm),
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hF, ha0]
  rw [hF]
  simp only
  rw [integral_const_mul, hEuler n hn]
  ring

/-- **Rankin's integral over the strip.** Let $k$ be an integer, and let
$f = \sum_{n \ge 1} a_n q^n$ and $g = \sum_{n \ge 1} b_n q^n$, $q = e^{2\pi i z}$, be given by
expansions converging absolutely on the upper half-plane; the absolute convergence is a hypothesis
of this declaration. (For cusp forms on $\Gamma_1(N)$ such expansions come from the separate
$q$-expansion theorem; this declaration does not prove them.) For real $\sigma$ with
$\sigma + k - 1 > 0$,
$$\int_0^\infty \int_0^1 |f(z)|^2\, y^{\sigma + k}\, \frac{dx\, dy}{y^2} =
(4\pi)^{-(\sigma + k - 1)}\, \Gamma(\sigma + k - 1) \sum_{n \ge 1} |a_n|^2\, n^{-(\sigma + k -
1)},$$
both sides in $[0, \infty]$. If, for some $s \in \mathbb{C}$ with
$\sigma = \operatorname{Re}(s) > 1 - k$, the integrals of $|f|^2 y^{\sigma + k - 2}$ and
$|g|^2 y^{\sigma + k - 2}$ over the strip are finite, then
$\sum_n a_n \overline{b_n}\, n^{-(s + k - 1)}$ converges absolutely and
$$\int_0^\infty \int_0^1 f(z)\, \overline{g(z)}\, y^{s + k}\, \frac{dx\, dy}{y^2} =
(4\pi)^{-(s + k - 1)}\, \Gamma(s + k - 1) \sum_{n \ge 1} a_n \overline{b_n}\, n^{-(s + k - 1)}.$$
Here $z = x + iy$, $f$ is `qSeries a`, the strip is $0 < x \le 1$, $y > 0$, and the coefficients are
indexed from $0$ with $a_0 = b_0 = 0$.

Source: H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture
21 (notes by B. Mirza): formulas (3) and (4), the integral over $0 \le x \le 1$ of the product of
the two expansions, "the innermost parentheses is equal to the Kronecker delta function", and the
change of variable $u = 4\pi n y$, for level one. -/
theorem rankin_integral_strip (k : ℤ) (a b : ℕ → ℂ) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : ∀ y : ℝ, 0 < y → Summable fun n : ℕ => ‖a n‖ * Real.exp (-(2 * π * n * y)))
    (hb : ∀ y : ℝ, 0 < y → Summable fun n : ℕ => ‖b n‖ * Real.exp (-(2 * π * n * y))) :
    (∀ σ : ℝ, 0 < σ + k - 1 →
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (‖qSeries a (x + y * I)‖ ^ 2 * y ^ (σ + k - 2)) =
        ENNReal.ofReal ((4 * π) ^ (-(σ + k - 1)) * Real.Gamma (σ + k - 1)) *
          ∑' n : ℕ, ENNReal.ofReal (‖a n‖ ^ 2 * (n : ℝ) ^ (-(σ + k - 1)))) ∧
    (∀ s : ℂ, 1 - k < s.re →
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (‖qSeries a (x + y * I)‖ ^ 2 * y ^ (s.re + k - 2)) ≠ ⊤ →
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (‖qSeries b (x + y * I)‖ ^ 2 * y ^ (s.re + k - 2)) ≠ ⊤ →
      Summable (fun n : ℕ => ‖a n * (starRingEnd ℂ) (b n) * (n : ℂ) ^ (-(s + k - 1))‖) ∧
      ∫ y in Ioi (0 : ℝ), (∫ x in (0 : ℝ)..1,
          qSeries a (x + y * I) * (starRingEnd ℂ) (qSeries b (x + y * I))) *
            (y : ℂ) ^ (s + k - 2) =
        (4 * π : ℂ) ^ (-(s + k - 1)) * Complex.Gamma (s + k - 1) *
          ∑' n : ℕ, a n * (starRingEnd ℂ) (b n) * (n : ℂ) ^ (-(s + k - 1))) := by
  refine ⟨fun σ hσ => ?_, fun s hs hfa hfb => ?_⟩
  · have h := lintegral_strip_norm_sq_qSeries a ha0 ha hσ
    rw [show σ + k - 1 - 1 = σ + k - 2 by ring] at h
    rw [h, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.Gamma_pos_of_pos hσ).le), Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  · have hw : 0 < (s + k - 1).re := by simp; linarith
    have hre : (s + k - 1).re - 1 = s.re + k - 2 := by simp; ring
    have h := integral_strip_qSeries_mul_conj a b ha0 hb0 ha hb hw (by rwa [hre])
      (by rwa [hre])
    rw [show s + k - 1 - 1 = s + k - 2 by ring] at h
    exact h

end MetaMathlibExt

end
