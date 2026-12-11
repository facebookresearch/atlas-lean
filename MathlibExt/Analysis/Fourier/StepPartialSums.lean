/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fourier partial sums of the unit step at its jump

For the step equal to $0$ on $(-\pi,0)$ and $1$ on $(0,\pi)$, the coefficient $c_0$ is $1/2$ and
for $n\ne0$ the coefficients $c_n$ and $c_{-n}$ cancel, because $e^{in\pi}=e^{-in\pi}$. Hence
every symmetric partial sum at $0$ equals $1/2$, the average of the two one-sided limits.
-/

public section

open Complex MeasureTheory intervalIntegral Set Filter
open scoped Real Topology Interval

namespace FourierStepPartialSums

private theorem ae_restrict_uIoc_of_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ}
    (h : ∀ x ∈ Ioo a b, f x = g x) : ∀ᵐ x ∂volume, x ∈ Ι a b → f x = g x := by
  have hb : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b :=
    compl_mem_ae_iff.mpr (measure_singleton b)
  filter_upwards [hb] with x hxb hx
  rw [uIoc_of_le hab] at hx
  exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

/-- The integral over `(-π, π)` against a step equal to `0` then `1`. -/
private theorem integral_step_mul (φ : ℝ → ℂ) (h0 : ∀ x ∈ Ioo (-π) 0, φ x = 0)
    (h1 : ∀ x ∈ Ioo 0 π, φ x = 1) (n : ℤ) :
    ∫ x in (-π)..π, φ x * Complex.exp (-(n : ℂ) * I * x) =
      ∫ x in (0 : ℝ)..π, Complex.exp (-(n : ℂ) * I * x) := by
  have hc : Continuous fun x : ℝ ↦ Complex.exp (-(n : ℂ) * I * x) := by fun_prop
  have hleft : IntervalIntegrable (fun x ↦ φ x * Complex.exp (-(n : ℂ) * I * x)) volume (-π) 0 :=
    (intervalIntegrable_const (c := (0 : ℂ))).congr_ae ?_
  · have hright : IntervalIntegrable (fun x ↦ φ x * Complex.exp (-(n : ℂ) * I * x)) volume 0 π :=
      (hc.intervalIntegrable 0 π).congr_ae ?_
    · rw [← integral_add_adjacent_intervals hleft hright]
      rw [integral_congr_ae (g := fun _ ↦ (0 : ℂ)) (ae_restrict_uIoc_of_Ioo
        (by linarith [Real.pi_pos]) fun x hx ↦ by simp [h0 x hx])]
      rw [integral_congr_ae (g := fun x ↦ Complex.exp (-(n : ℂ) * I * x)) (ae_restrict_uIoc_of_Ioo
        Real.pi_pos.le fun x hx ↦ by simp [h1 x hx])]
      simp
    · refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
      filter_upwards [ae_restrict_uIoc_of_Ioo Real.pi_pos.le fun x hx ↦
        (show Complex.exp (-(n : ℂ) * I * x) = φ x * Complex.exp (-(n : ℂ) * I * x) by
          simp [h1 x hx])] with x hx hmem using hx hmem
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [ae_restrict_uIoc_of_Ioo (by linarith [Real.pi_pos] : -π ≤ 0) fun x hx ↦
      (show (0 : ℂ) = φ x * Complex.exp (-(n : ℂ) * I * x) by simp [h0 x hx])] with x hx hmem
      using hx hmem

private theorem exp_neg_eq_exp (n : ℤ) :
    Complex.exp (-(n : ℂ) * I * π) = Complex.exp ((n : ℂ) * I * π) := by
  have h := exp_int_mul_two_pi_mul_I n
  rw [← mul_right_inj' (Complex.exp_ne_zero (-(n : ℂ) * I * π)), ← Complex.exp_add,
    show -(n : ℂ) * I * π + -(n : ℂ) * I * π = -((n : ℂ) * (2 * π * I)) by ring,
    Complex.exp_neg, h, inv_one, ← Complex.exp_add,
    show -(n : ℂ) * I * π + (n : ℂ) * I * π = 0 by ring, Complex.exp_zero]

/-- **Every symmetric Fourier partial sum of the step at its jump equals one half.** Let
$\varphi:\mathbb R\to\mathbb C$ satisfy $\varphi(x)=0$ for $-\pi<x<0$ and $\varphi(x)=1$ for
$0<x<\pi$, with arbitrary values elsewhere, and let
$c_n=\frac1{2\pi}\int_{-\pi}^{\pi}\varphi(x)e^{-inx}\,dx$. For each integer $N\ge0$, the
partial sum $s_N(\varphi;0)=\sum_{n=-N}^{N}c_ne^{in\cdot0}$ equals $1/2$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/realanal2.pdf),
Exercise 11.8.12(a), p. 207, asks for the limit at the jump of the periodic step. The exact
value for every partial sum, without assuming periodicity, is derived here. -/
theorem partialSum_step_zero (φ : ℝ → ℂ) (h0 : ∀ x ∈ Ioo (-π) 0, φ x = 0)
    (h1 : ∀ x ∈ Ioo 0 π, φ x = 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (1 / (2 * π) : ℂ) *
        (∫ x in (-π)..π, φ x * Complex.exp (-(n : ℂ) * I * x)) *
        Complex.exp ((n : ℂ) * I * (0 : ℝ)) = 1 / 2 := by
  set c : ℤ → ℂ := fun n ↦ (1 / (2 * π) : ℂ) *
    (∫ x in (-π)..π, φ x * Complex.exp (-(n : ℂ) * I * x)) *
    Complex.exp ((n : ℂ) * I * (0 : ℝ)) with hcdef
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc0 : c 0 = 1 / 2 := by
    simp only [hcdef, integral_step_mul φ h0 h1]
    simp
    field_simp
  -- for `n ≠ 0` the integral is `(exp (-n i π) - 1) / (-n i)`
  have hint : ∀ n : ℤ, n ≠ 0 → ∫ x in (0 : ℝ)..π, Complex.exp (-(n : ℂ) * I * x) =
      (Complex.exp (-(n : ℂ) * I * π) - 1) / (-(n : ℂ) * I) := by
    intro n hn
    have hne : -(n : ℂ) * I ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hn)) I_ne_zero
    rw [integral_exp_mul_complex hne]
    simp
  have hpair : ∀ n : ℤ, n ≠ 0 → c n + c (-n) = 0 := by
    intro n hn
    have hn' : -n ≠ 0 := neg_ne_zero.mpr hn
    simp only [hcdef, integral_step_mul φ h0 h1, hint n hn, hint (-n) hn']
    push_cast
    rw [neg_neg, exp_neg_eq_exp n]
    have hnz : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    field_simp
    ring_nf
  -- subtract the central term and pair `n` with `-n`
  have hsum : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (c n - if n = 0 then 1 / 2 else 0) = 0 := by
    refine Finset.sum_involution (fun n _ ↦ -n) (fun n _ ↦ ?_) (fun n _ hne ↦ ?_)
      (fun n hn ↦ ?_) (fun n _ ↦ neg_neg n)
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [hc0]
      · have := hpair n hn
        simp only [hn, neg_eq_zero, ite_false, sub_zero]
        exact this
    · intro h
      have hn : n = 0 := by omega
      subst hn
      simp [hc0] at hne
    · rw [Finset.mem_Icc] at hn ⊢; omega
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', sub_eq_zero] at hsum
  simpa [hmem] using hsum

/-- **Fourier partial sums of the step converge to one half at the jump.** Let
$\varphi:\mathbb R\to\mathbb C$ be $2\pi$-periodic with $\varphi(x)=0$ for $-\pi<x<0$ and
$\varphi(x)=1$ for $0<x<\pi$, the values $\varphi(0)$ and $\varphi(\pi)$ being arbitrary, and let
$c_n=\frac1{2\pi}\int_{-\pi}^{\pi}\varphi(x)e^{-inx}\,dx$. Then
$\lim_{N\to\infty}s_N(\varphi;0)=1/2$, where $s_N(\varphi;0)=\sum_{n=-N}^{N}c_ne^{in\cdot0}$.

Periodicity is assumed as in the exercise, but the proof of the limit does not use it; see
`partialSum_step_zero`.

Source: posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/realanal2.pdf), Exercise 11.8.12(a), p. 207. -/
theorem tendsto_partialSum_step_zero (φ : ℝ → ℂ) (_hperiod : Function.Periodic φ (2 * π))
    (h0 : ∀ x ∈ Ioo (-π) 0, φ x = 0) (h1 : ∀ x ∈ Ioo 0 π, φ x = 1) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (1 / (2 * π) : ℂ) *
        (∫ x in (-π)..π, φ x * Complex.exp (-(n : ℂ) * I * x)) *
        Complex.exp ((n : ℂ) * I * (0 : ℝ))) atTop (𝓝 (1 / 2)) :=
  tendsto_const_nhds.congr fun N ↦ (partialSum_step_zero φ h0 h1 N).symm

end FourierStepPartialSums
