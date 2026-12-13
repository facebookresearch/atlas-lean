/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.DiscreteTimeFourier.TransformL1
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Frequency responses of discrete-time filters

The frequency response of a filter with an absolutely summable impulse response $h$ is its
discrete-time Fourier transform, `MathlibExt.Analysis.Fourier.DiscreteTimeFourier.dtft`, read at a
real frequency. This module computes the frequency response of the one-pole filter
$y(k+1) = a\,y(k) + (1 - a)\,u(k)$ with $|a| < 1$, shows that complex exponentials are
eigenfunctions of convolution in discrete and continuous time, and computes the frequency
response of the moving-average filter with its zeros.

## Main results

* `onePoleFilter_frequencyResponse`: the impulse response of the one-pole filter is absolutely
  summable, and its frequency response, dc gain and squared magnitude, with its monotonicity.
* `complexExp_eigenfunctions_and_movingAverage`: convolution with $e^{2\pi i \nu n}$ multiplies it
  by the frequency response, in discrete and continuous time, and the moving-average filter's
  frequency response, magnitude and zeros.

## Implementation notes

* Frequencies are read through `dtft x ((ν : ℝ) : UnitAddCircle)`, where $\nu$ is in cycles per
  sample, so the angular frequency $\theta$ of the one-pole page is $\nu = \theta / (2\pi)$.
* The real-frequency formula of the transform is taken from
  `discreteTimeFourierTransform_l1`.
* The continuous-time transform is Mathlib's `𝓕`, with
  $\hat h(f) = \int h(\tau) e^{-2\pi i f \tau}\,d\tau$.

## References

* M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*, Cambridge
  University Press, 2014, free version v1.1: Section 3.4, the eigensequences (3.77)–(3.79),
  p. 217, Table 3.4, p. 222, the frequency response (3.110a), p. 227, and Example 3.18,
  pp. 229–230; Section 4.4.1, the eigenfunctions (4.37)–(4.39), pp. 359–360.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped lp Real FourierTransform ENNReal

namespace MathlibExt.InformationTheory.DiscreteTimeFilters

open MathlibExt.Analysis.Fourier.DiscreteTimeFourier

section Helpers

-- An absolutely summable sequence on `ℤ` is in `ℓ¹`.
private lemma memℓp_one_of_summable {f : ℤ → ℂ} (hf : Summable fun k => ‖f k‖) :
    Memℓp f 1 :=
  memℓp_gen (by simpa using hf)

-- The coordinates of an element of `ℓ¹` are absolutely summable.
private lemma summable_norm_of_l1 (x : ℓ¹(ℤ, ℂ)) : Summable fun k => ‖x k‖ := by
  simpa using (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).1 (lp.memℓp x)

-- The transform at a real frequency, from `discreteTimeFourierTransform_l1`.
private lemma dtft_real (x : ℓ¹(ℤ, ℂ)) (ν : ℝ) :
    dtft x (ν : UnitAddCircle) =
      ∑' n : ℤ, x n * Complex.exp (-2 * π * Complex.I * (ν : ℂ) * n) :=
  (discreteTimeFourierTransform_l1 x).2.2.1 ν

-- `e^{i t}` has modulus `1` for real `t`.
private lemma norm_exp_real_mul_I (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

end Helpers

section OnePole

-- `|1 - a e^{-iθ}|² = 1 - 2 a cos θ + a²`.
private lemma normSq_one_sub_mul_exp (a θ : ℝ) :
    Complex.normSq (1 - (a : ℂ) * Complex.exp (-θ * Complex.I)) =
      1 - 2 * a * Real.cos θ + a ^ 2 := by
  have he : Complex.exp (-θ * Complex.I) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [show (-θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [he, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

-- The denominator `1 - 2 a cos θ + a²` is positive when `|a| < 1`.
private lemma denom_pos {a : ℝ} (ha : |a| < 1) (θ : ℝ) : 0 < 1 - 2 * a * Real.cos θ + a ^ 2 := by
  have h1 : a * Real.cos θ ≤ |a| := by
    calc a * Real.cos θ ≤ |a * Real.cos θ| := le_abs_self _
      _ = |a| * |Real.cos θ| := abs_mul _ _
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg a)
      _ = |a| := mul_one _
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (a * Real.sin θ), sq_nonneg (1 - a * Real.cos θ)]

end OnePole

/-- **Frequency response of the discrete-time one-pole filter.** Let $a$ be a real number with
$|a| < 1$, and let $h : \mathbb{Z} \to \mathbb{C}$ be given by $h_k = 0$ for $k \le 0$ and
$h_k = (1 - a) a^{k-1}$ for $k \ge 1$. Then $h$ is the impulse response of the causal filter
$y(k+1) = a\,y(k) + (1 - a)\,u(k)$ started at rest: $h_k = 0$ for $k \le 0$ and
$h_{k+1} = a h_k + (1 - a) \delta_k$ for every $k \in \mathbb{Z}$, where $\delta_k$ is $1$ for
$k = 0$ and $0$ otherwise. Moreover $h \in \ell^1(\mathbb{Z})$, and its frequency response
$H(e^{i\theta}) = \sum_{k \in \mathbb{Z}} h_k e^{-ik\theta}$ at $\theta \in \mathbb{R}$, the
discrete-time Fourier transform of $h$ at the frequency $\theta / (2\pi)$ in cycles per sample,
satisfies:

1. $H(e^{i\theta}) = \dfrac{(1 - a)\, e^{-i\theta}}{1 - a e^{-i\theta}}$ for every
   $\theta \in \mathbb{R}$;
2. the dc gain is $H(1) = 1$;
3. $|H(e^{i\theta})|^2 = \dfrac{(1 - a)^2}{1 - 2a\cos\theta + a^2}$ for every
   $\theta \in \mathbb{R}$, with $|H(e^{i\pi})|^2 = \left(\frac{1 - a}{1 + a}\right)^2$; if
   $0 < a$, then $|H(e^{i\theta})|^2$ is strictly decreasing in $\theta \in [0, \pi]$, from $1$ at
   $\theta = 0$ to $\left(\frac{1 - a}{1 + a}\right)^2$ at $\theta = \pi$, and if $a < 0$, then
   $|H(e^{i\theta})|$ is strictly increasing in $\theta \in [0, \pi]$.

Source: M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*,
Cambridge University Press, 2014 (free version v1.1): the transform pair
$\alpha^n u_n \leftrightarrow 1/(1 - \alpha e^{-j\omega})$ for $|\alpha| < 1$ and the shift in
time (Table 3.4, p. 222), which give part 1, and the frequency response (3.110a) (Section 3.4.4,
p. 227); the impulse response of the recursion, parts 2 and 3 and the monotonicity are derived
here. -/
theorem onePoleFilter_frequencyResponse (a : ℝ) (ha : |a| < 1) :
    let h : ℤ → ℂ := fun k => if 1 ≤ k then (1 - a) * (a : ℂ) ^ (k - 1).toNat else 0
    (∀ k ≤ 0, h k = 0) ∧
    (∀ k : ℤ, h (k + 1) = a * h k + (1 - a) * if k = 0 then (1 : ℂ) else 0) ∧
    ∃ x : ℓ¹(ℤ, ℂ), (∀ k, x k = h k) ∧
      (∀ θ : ℝ, dtft x ((θ / (2 * π) : ℝ) : UnitAddCircle) =
        (1 - a) * Complex.exp (-θ * Complex.I) / (1 - a * Complex.exp (-θ * Complex.I))) ∧
      dtft x ((0 : ℝ) : UnitAddCircle) = 1 ∧
      (∀ θ : ℝ, ‖dtft x ((θ / (2 * π) : ℝ) : UnitAddCircle)‖ ^ 2 =
        (1 - a) ^ 2 / (1 - 2 * a * Real.cos θ + a ^ 2)) ∧
      ‖dtft x ((π / (2 * π) : ℝ) : UnitAddCircle)‖ ^ 2 = ((1 - a) / (1 + a)) ^ 2 ∧
      (0 < a → StrictAntiOn
        (fun θ : ℝ => ‖dtft x ((θ / (2 * π) : ℝ) : UnitAddCircle)‖ ^ 2) (Icc 0 π)) ∧
      (a < 0 → StrictMonoOn
        (fun θ : ℝ => ‖dtft x ((θ / (2 * π) : ℝ) : UnitAddCircle)‖) (Icc 0 π)) := by
  intro h
  have ha1 : a < 1 := (abs_lt.1 ha).2
  have ha1' : -1 < a := (abs_lt.1 ha).1
  have hneg : ∀ k ≤ 0, h k = 0 := fun k hk => by
    simp only [h]
    rw [ite_eq_right (by omega)]
  have hpos : ∀ m : ℕ, h ((m : ℤ) + 1) = (1 - a) * (a : ℂ) ^ m := fun m => by
    simp only [h]
    rw [ite_eq_left (by omega)]
    congr 2
    omega
  -- The recursion.
  have hrec : ∀ k : ℤ, h (k + 1) = a * h k + (1 - a) * if k = 0 then (1 : ℂ) else 0 := by
    intro k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · rw [hneg (k + 1) (by omega), hneg k hk.le, ite_eq_right hk.ne]
      ring
    · rw [hneg 0 le_rfl, ite_eq_left rfl]
      simpa using hpos 0
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      rw [ite_eq_right (by omega), show (m : ℤ) + 1 + 1 = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
        hpos, hpos, pow_succ]
      ring
  -- `h` is absolutely summable.
  have hsum_nat : HasSum (fun m : ℕ => ‖h ((m : ℤ) + 1)‖) (|1 - a| * (1 - |a|)⁻¹) := by
    have := (hasSum_geometric_of_lt_one (abs_nonneg a) ha).mul_left |1 - a|
    refine this.congr_fun fun m => ?_
    rw [hpos, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show ((1 : ℂ) - a) = ((1 - a : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
  have hmem : Memℓp h 1 := by
    refine memℓp_one_of_summable ?_
    have h1 : HasSum (fun n : ℕ => ‖h n‖) (|1 - a| * (1 - |a|)⁻¹) := by
      refine (hasSum_nat_add_iff' 1).1 ?_
      simpa [hneg 0 le_rfl] using hsum_nat
    have h2 : HasSum (fun n : ℕ => ‖h (-((n : ℤ) + 1))‖) 0 := by
      have : (fun n : ℕ => ‖h (-((n : ℤ) + 1))‖) = fun _ => 0 := by
        funext n
        rw [hneg _ (by omega), norm_zero]
      rw [this]
      exact hasSum_zero
    exact (h1.of_nat_of_neg_add_one h2).summable
  let x : ℓ¹(ℤ, ℂ) := ⟨h, hmem⟩
  have hxk : ∀ k, x k = h k := fun _ => rfl
  refine ⟨hneg, hrec, x, hxk, ?_⟩
  -- Part 1: the geometric series.
  have hH : ∀ θ : ℝ, dtft x ((θ / (2 * π) : ℝ) : UnitAddCircle) =
      (1 - a) * Complex.exp (-θ * Complex.I) / (1 - a * Complex.exp (-θ * Complex.I)) := by
    intro θ
    set e := Complex.exp (-θ * Complex.I) with he
    have hnorm : ‖(a : ℂ) * e‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, he,
        show (-θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_exp_real_mul_I, mul_one]
      exact ha
    let F : ℤ → ℂ := fun k => x k * Complex.exp (-2 * π * Complex.I * ((θ / (2 * π) : ℝ) : ℂ) * k)
    have hterm : ∀ m : ℕ, F ((m + 1 : ℕ) : ℤ) = (1 - a) * e * ((a : ℂ) * e) ^ m := fun m => by
      simp only [F]
      rw [hxk, show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring, hpos, mul_pow,
        show -2 * (π : ℂ) * Complex.I * ((θ / (2 * π) : ℝ) : ℂ) * (((m : ℤ) + 1 : ℤ) : ℂ) =
          ((m + 1 : ℕ) : ℂ) * (-θ * Complex.I) by push_cast; field_simp,
        Complex.exp_nat_mul, ← he, pow_succ]
      ring
    have hs1 : HasSum (fun m : ℕ => F ((m + 1 : ℕ) : ℤ)) ((1 - a) * e * (1 - a * e)⁻¹) :=
      ((hasSum_geometric_of_norm_lt_one hnorm).mul_left ((1 - a) * e)).congr_fun
        fun m => hterm m
    have hs2 : HasSum (fun n : ℕ => F n) ((1 - a) * e * (1 - a * e)⁻¹) := by
      refine (hasSum_nat_add_iff' 1).1 ?_
      have h0 : F ((0 : ℕ) : ℤ) = 0 := by
        simp only [F]
        rw [hxk, hneg _ (by omega), zero_mul]
      simpa only [Finset.range_one, Finset.sum_singleton, h0, sub_zero] using hs1
    have hs3 : HasSum (fun n : ℕ => F (-((n : ℤ) + 1))) 0 := by
      have : (fun n : ℕ => F (-((n : ℤ) + 1))) = fun _ => 0 := by
        funext n
        simp only [F]
        rw [hxk, hneg _ (by omega), zero_mul]
      rw [this]
      exact hasSum_zero
    have hall : HasSum F ((1 - a) * e * (1 - a * e)⁻¹ + 0) := hs2.of_nat_of_neg_add_one hs3
    rw [add_zero] at hall
    rw [dtft_real, div_eq_mul_inv]
    exact hall.tsum_eq
  -- The squared magnitude.
  have hsq : ∀ θ : ℝ, ‖dtft x ((θ / (2 * π) : ℝ) : UnitAddCircle)‖ ^ 2 =
      (1 - a) ^ 2 / (1 - 2 * a * Real.cos θ + a ^ 2) := by
    intro θ
    rw [hH, Complex.sq_norm, Complex.normSq_div, Complex.normSq_mul,
      normSq_one_sub_mul_exp, show ((1 : ℂ) - a) = ((1 - a : ℝ) : ℂ) by push_cast; ring,
      Complex.normSq_ofReal, show (-θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.normSq_eq_norm_sq, norm_exp_real_mul_I]
    ring
  refine ⟨hH, ?_, hsq, ?_, fun hapos => ?_, fun haneg => ?_⟩
  · -- The dc gain.
    have := hH 0
    rw [zero_div] at this
    rw [this]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
    have : (1 : ℂ) - a ≠ 0 := by
      rw [show ((1 : ℂ) - a) = ((1 - a : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast (sub_pos.2 ha1).ne'
    exact div_self this
  · -- The value at `θ = π`.
    rw [hsq, Real.cos_pi, div_pow]
    congr 1
    ring
  · -- Strictly decreasing for `0 < a`.
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    simp only [hsq]
    have hc := Real.strictAntiOn_cos hθ₁ hθ₂ hlt
    have hnum : 0 < (1 - a) ^ 2 := by nlinarith
    exact div_lt_div_of_pos_left hnum (denom_pos ha θ₁) (by nlinarith)
  · -- Strictly increasing for `a < 0`.
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    have hc := Real.strictAntiOn_cos hθ₁ hθ₂ hlt
    have hnum : 0 < (1 - a) ^ 2 := by nlinarith
    have h2 : ‖dtft x ((θ₁ / (2 * π) : ℝ) : UnitAddCircle)‖ ^ 2 <
        ‖dtft x ((θ₂ / (2 * π) : ℝ) : UnitAddCircle)‖ ^ 2 := by
      rw [hsq, hsq]
      exact div_lt_div_of_pos_left hnum (denom_pos ha θ₂) (by nlinarith)
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

section MovingAverage

-- For a real `ν` that is not an integer, `sin (π ν) ≠ 0`.
private lemma sin_pi_mul_ne_zero {ν : ℝ} (hν : ∀ m : ℤ, ν ≠ m) : Real.sin (π * ν) ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
  apply hν n
  have : ν * π = (n : ℝ) * π := by rw [hn]; ring
  exact mul_right_cancel₀ Real.pi_ne_zero this

-- For a real `ν` that is not an integer, `e^{-2πiν} ≠ 1`.
private lemma exp_neg_two_pi_I_ne_one {ν : ℝ} (hν : ∀ m : ℤ, ν ≠ m) :
    Complex.exp (-2 * π * Complex.I * ν) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  apply hν (-n)
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : (2 * π * Complex.I : ℂ) * (ν : ℂ) = (2 * π * Complex.I) * ((-n : ℤ) : ℂ) := by
    push_cast
    linear_combination -hn
  exact_mod_cast mul_left_cancel₀ h2 this

-- `|e^{-2πit} - 1| = 2 |sin (π t)|`.
private lemma norm_exp_neg_two_pi_I_sub_one (t : ℝ) :
    ‖Complex.exp (-2 * π * Complex.I * t) - 1‖ = 2 * |Real.sin (π * t)| := by
  rw [show -2 * (π : ℂ) * Complex.I * t = Complex.I * ((-2 * π * t : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show -2 * π * t / 2 = -(π * t) by ring, Real.sin_neg, abs_neg]

end MovingAverage

/-- **Complex exponentials are eigenfunctions of convolution; the moving-average filter.**

1. Discrete time. Let $h \in \ell^1(\mathbb{Z}; \mathbb{C})$ have discrete-time Fourier transform
   $H(\nu) = \sum_{k \in \mathbb{Z}} h_k e^{-2\pi i \nu k}$ for $\nu \in \mathbb{R}$. For every
   $\nu \in \mathbb{R}$ and $n \in \mathbb{Z}$, the series
   $(h * e_\nu)(n) = \sum_{k \in \mathbb{Z}} h_k e^{2\pi i \nu (n - k)}$ defining the convolution
   of $h$ with $e_\nu(n) = e^{2\pi i \nu n}$ converges absolutely, and
   $(h * e_\nu)(n) = H(\nu)\, e^{2\pi i \nu n}$.
2. Continuous time. Let $h : \mathbb{R} \to \mathbb{C}$ be integrable, with Fourier transform
   $\hat h(f) = \int_{\mathbb{R}} h(\tau) e^{-2\pi i f \tau}\, d\tau$. For all
   $f, t \in \mathbb{R}$, the integral
   $(h * e_f)(t) = \int_{\mathbb{R}} h(\tau) e^{2\pi i f (t - \tau)}\, d\tau$ converges absolutely
   and equals $\hat h(f)\, e^{2\pi i f t}$.
3. Moving average. For an integer $M \ge 1$, the causal $M$-tap moving average, $h_k = 1/M$ for
   $0 \le k < M$ and $h_k = 0$ otherwise, is in $\ell^1(\mathbb{Z}; \mathbb{C})$, and its
   transform satisfies $H(\nu) = \frac{1}{M} \sum_{k=0}^{M-1} e^{-2\pi i \nu k}$ for every
   $\nu \in \mathbb{R}$,
   $|H(\nu)| = \left| \frac{\sin(\pi M \nu)}{M \sin(\pi \nu)} \right|$ for
   $\nu \notin \mathbb{Z}$, and $H(\nu) = 1$ for $\nu \in \mathbb{Z}$; for $0 < \nu < 1$,
   $H(\nu) = 0$ if and only if $\nu = j / M$ for an integer $j$ with $0 < j < M$.

Source: M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*,
Cambridge University Press, 2014 (free version v1.1): the eigensequence property (3.77)–(3.79)
(Section 3.4, p. 217), stated there for an impulse response in $\ell^1(\mathbb{Z})$ and the
angular frequency $\omega = 2\pi\nu$; the eigenfunction property (4.37)–(4.39) (Section 4.4.1,
pp. 359–360), stated there for an impulse response in $L^1(\mathbb{R})$ and $\omega = 2\pi f$;
and Example 3.18 (pp. 229–230), the frequency response of the centered moving average of odd
length; part 3 for the causal filter and every $M$, with the zeros, is derived here. -/
theorem complexExp_eigenfunctions_and_movingAverage :
    (∀ (h : ℓ¹(ℤ, ℂ)) (ν : ℝ) (n : ℤ),
      Summable (fun k : ℤ => ‖h k * Complex.exp (2 * π * Complex.I * ν * ((n - k : ℤ) : ℂ))‖) ∧
      ∑' k : ℤ, h k * Complex.exp (2 * π * Complex.I * ν * ((n - k : ℤ) : ℂ)) =
        dtft h (ν : UnitAddCircle) * Complex.exp (2 * π * Complex.I * ν * n)) ∧
    (∀ h : ℝ → ℂ, Integrable h → ∀ f t : ℝ,
      Integrable (fun τ : ℝ => h τ * Complex.exp (2 * π * Complex.I * f * (t - τ))) ∧
      ∫ τ : ℝ, h τ * Complex.exp (2 * π * Complex.I * f * (t - τ)) =
        𝓕 h f * Complex.exp (2 * π * Complex.I * f * t)) ∧
    ∀ M : ℕ, 1 ≤ M → ∃ x : ℓ¹(ℤ, ℂ),
      (∀ k, x k = if 0 ≤ k ∧ k < M then (1 : ℂ) / M else 0) ∧
      (∀ ν : ℝ, dtft x (ν : UnitAddCircle) =
        (1 : ℂ) / M * ∑ k ∈ Finset.range M, Complex.exp (-2 * π * Complex.I * ν * k)) ∧
      (∀ ν : ℝ, (∀ m : ℤ, ν ≠ m) →
        ‖dtft x (ν : UnitAddCircle)‖ = |Real.sin (π * M * ν) / (M * Real.sin (π * ν))|) ∧
      (∀ m : ℤ, dtft x ((m : ℝ) : UnitAddCircle) = 1) ∧
      ∀ ν ∈ Ioo (0 : ℝ) 1, dtft x (ν : UnitAddCircle) = 0 ↔
        ∃ j : ℕ, 0 < j ∧ j < M ∧ ν = (j : ℝ) / M := by
  refine ⟨fun h ν n => ?_, fun h hh f t => ?_, fun M hM => ?_⟩
  · -- Discrete time.
    have hexp : ∀ k : ℤ, Complex.exp (2 * π * Complex.I * ν * ((n - k : ℤ) : ℂ)) =
        Complex.exp (2 * π * Complex.I * ν * n) *
          Complex.exp (-2 * π * Complex.I * (ν : ℂ) * k) := fun k => by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hnorm : ∀ k : ℤ,
        ‖h k * Complex.exp (2 * π * Complex.I * ν * ((n - k : ℤ) : ℂ))‖ = ‖h k‖ := fun k => by
      rw [norm_mul, show 2 * (π : ℂ) * Complex.I * ν * ((n - k : ℤ) : ℂ) =
          ((2 * π * ν * (n - k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_exp_real_mul_I, mul_one]
    refine ⟨by simpa only [hnorm] using summable_norm_of_l1 h, ?_⟩
    calc ∑' k : ℤ, h k * Complex.exp (2 * π * Complex.I * ν * ((n - k : ℤ) : ℂ))
        = ∑' k : ℤ, Complex.exp (2 * π * Complex.I * ν * n) *
            (h k * Complex.exp (-2 * π * Complex.I * (ν : ℂ) * k)) :=
          tsum_congr fun k => by rw [hexp]; ring
      _ = Complex.exp (2 * π * Complex.I * ν * n) *
            ∑' k : ℤ, h k * Complex.exp (-2 * π * Complex.I * (ν : ℂ) * k) := tsum_mul_left
      _ = dtft h (ν : UnitAddCircle) * Complex.exp (2 * π * Complex.I * ν * n) := by
          rw [dtft_real, mul_comm]
  · -- Continuous time.
    have hnorm : ∀ τ : ℝ, ‖h τ * Complex.exp (2 * π * Complex.I * f * (t - τ))‖ = ‖h τ‖ :=
      fun τ => by
        rw [norm_mul, show 2 * (π : ℂ) * Complex.I * f * (t - τ) =
            ((2 * π * f * (t - τ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          norm_exp_real_mul_I, mul_one]
    refine ⟨hh.norm.mono' (hh.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (ae_of_all _ fun τ => (hnorm τ).le), ?_⟩
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    have : Complex.exp (2 * π * Complex.I * f * (t - τ)) =
        Complex.exp (((-2 * π * τ * f : ℝ) : ℂ) * Complex.I) *
          Complex.exp (2 * π * Complex.I * f * t) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [smul_eq_mul]
    rw [this]
    ring
  · -- The moving average.
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    let m : ℤ → ℂ := fun k => if 0 ≤ k ∧ k < M then (1 : ℂ) / M else 0
    let s : Finset ℤ := (Finset.range M).map ⟨((↑) : ℕ → ℤ), Nat.cast_injective⟩
    have hs : ∀ k ∉ s, m k = 0 := by
      intro k hk
      have hk' : ¬(0 ≤ k ∧ k < M) := fun ⟨h0, h1⟩ => hk (Finset.mem_map.2
        ⟨k.toNat, Finset.mem_range.2 (by omega), by simp [Int.toNat_of_nonneg h0]⟩)
      simp only [m]
      rw [ite_eq_right hk']
    have hmem : Memℓp m 1 := memℓp_one_of_summable
      (summable_of_ne_finset_zero (s := s) fun k hk => by rw [hs k hk, norm_zero])
    let x : ℓ¹(ℤ, ℂ) := ⟨m, hmem⟩
    have hxk : ∀ k, x k = m k := fun _ => rfl
    have hH : ∀ ν : ℝ, dtft x (ν : UnitAddCircle) =
        (1 : ℂ) / M * ∑ k ∈ Finset.range M, Complex.exp (-2 * π * Complex.I * ν * k) := by
      intro ν
      rw [dtft_real, tsum_eq_sum (s := s) fun k hk => by rw [hxk, hs k hk, zero_mul],
        Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Function.Embedding.coeFn_mk]
      rw [hxk]
      simp only [m]
      rw [ite_eq_left ⟨by omega, by exact_mod_cast Finset.mem_range.1 hk⟩]
      push_cast
      ring
    have hw : ∀ ν : ℝ, ∀ k : ℕ, Complex.exp (-2 * π * Complex.I * ν * k) =
        Complex.exp (-2 * π * Complex.I * ν) ^ k := fun ν k => by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hnorm : ∀ ν : ℝ, (∀ m : ℤ, ν ≠ m) →
        ‖dtft x (ν : UnitAddCircle)‖ = |Real.sin (π * M * ν) / (M * Real.sin (π * ν))| := by
      intro ν hν
      have hne := exp_neg_two_pi_I_ne_one hν
      have hsin := sin_pi_mul_ne_zero hν
      rw [hH, Finset.sum_congr rfl fun k _ => hw ν k, geom_sum_eq hne, ← Complex.exp_nat_mul,
        norm_mul, norm_div, norm_div, show (M : ℂ) * (-2 * π * Complex.I * ν) =
          -2 * π * Complex.I * ((M * ν : ℝ) : ℂ) by push_cast; ring,
        norm_exp_neg_two_pi_I_sub_one, norm_exp_neg_two_pi_I_sub_one,
        show π * (M * ν) = π * M * ν by ring, norm_one, Complex.norm_natCast,
        abs_div, abs_mul, Nat.abs_cast]
      have : |Real.sin (π * ν)| ≠ 0 := abs_ne_zero.2 hsin
      field_simp
    refine ⟨x, hxk, hH, hnorm, fun j => ?_, fun ν hν => ?_⟩
    · -- The value at integers.
      rw [hH]
      have h1 : ∀ k : ℕ, Complex.exp (-2 * π * Complex.I * ((j : ℝ) : ℂ) * k) = 1 := fun k =>
        Complex.exp_eq_one_iff.2 ⟨-(j * k), by push_cast; ring⟩
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      field_simp
    · -- The zeros in `(0, 1)`.
      obtain ⟨h0, h1⟩ := hν
      have hν' : ∀ m : ℤ, ν ≠ m := fun m hm => by
        rcases le_or_gt m 0 with hm0 | hm0
        · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
          linarith
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
          linarith
      rw [← norm_eq_zero, hnorm ν hν', abs_eq_zero, div_eq_zero_iff,
        or_iff_left (mul_ne_zero hM0 (sin_pi_mul_ne_zero hν'))]
      constructor
      · intro hs0
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs0
        have hnM : (n : ℝ) = M * ν := by
          have : (n : ℝ) * π = (M * ν) * π := by rw [hn]; ring
          exact mul_right_cancel₀ Real.pi_ne_zero this
        have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        have hn0 : 0 < n := by
          have : (0 : ℝ) < n := by rw [hnM]; positivity
          exact_mod_cast this
        have hnlt : n < M := by
          have : (n : ℝ) < M := by rw [hnM]; nlinarith
          exact_mod_cast this
        refine ⟨n.toNat, by omega, by omega, ?_⟩
        rw [show ((n.toNat : ℕ) : ℝ) = (n : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn0.le, hnM]
        field_simp
      · rintro ⟨j, -, -, rfl⟩
        exact Real.sin_eq_zero_iff.2 ⟨(j : ℤ), by push_cast; field_simp⟩

end MathlibExt.InformationTheory.DiscreteTimeFilters
