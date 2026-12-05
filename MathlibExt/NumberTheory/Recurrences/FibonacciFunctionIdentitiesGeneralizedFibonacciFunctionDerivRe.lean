/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.SpecialFunctions.Pow.NegRpowBranch

/-!
# Real part of the derivative of the generalized Fibonacci function

For a generalized Fibonacci sequence `W` with parameter `p` and Binet constants
`σ = (p + √(p^2+4))/2` and `τ = (p - √(p^2+4))/2`, the complex-valued Fibonacci function
`w(x) = (A σ^x - B (-τ)^x e^{iπ(2m+1)x})/δ` has, at every integer `j`, real derivative
part `(W_{j+1} + W_{j-1}) ln σ / δ`.

## References

* Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*,
  Journal of Integer Sequences 27 (2024), Article 24.6.2 (arXiv `2311.06287v4`; the Binet
  constants and the Fibonacci function of the section "Justification of the method" are read
  from the journal TeX source).
-/

namespace MetaMathlibExt

private theorem abs_lt_sqrt_sq_add_four (p : ℝ) : |p| < √(p ^ 2 + 4) := by
  conv_lhs => rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))

private theorem binet_consts_sum (p σ τ : ℝ)
    (hσ : σ = (p + √(p ^ 2 + 4)) / 2) (hτ : τ = (p - √(p ^ 2 + 4)) / 2) :
    σ + τ = p := by
  rw [hσ, hτ]
  ring

private theorem binet_consts_mul (p σ τ : ℝ)
    (hσ : σ = (p + √(p ^ 2 + 4)) / 2) (hτ : τ = (p - √(p ^ 2 + 4)) / 2) :
    σ * τ = -1 := by
  have hs2 : √(p ^ 2 + 4) ^ 2 = p ^ 2 + 4 := Real.sq_sqrt (by positivity)
  rw [hσ, hτ]
  linear_combination -hs2 / 4

private theorem sigma_pos (p σ : ℝ)
    (hσ : σ = (p + √(p ^ 2 + 4)) / 2) : 0 < σ := by
  have hps := abs_lt_sqrt_sq_add_four p
  have hle := neg_abs_le p
  rw [hσ]
  linarith

private theorem tau_neg (p τ : ℝ)
    (hτ : τ = (p - √(p ^ 2 + 4)) / 2) : τ < 0 := by
  have hps := abs_lt_sqrt_sq_add_four p
  have hle := le_abs_self p
  rw [hτ]
  linarith

private theorem sigma_sq (p σ : ℝ)
    (hσ : σ = (p + √(p ^ 2 + 4)) / 2) : σ ^ 2 = p * σ + 1 := by
  have hs2 : √(p ^ 2 + 4) ^ 2 = p ^ 2 + 4 := Real.sq_sqrt (by positivity)
  rw [hσ]
  linear_combination hs2 / 4

private theorem tau_sq (p τ : ℝ)
    (hτ : τ = (p - √(p ^ 2 + 4)) / 2) : τ ^ 2 = p * τ + 1 := by
  have hs2 : √(p ^ 2 + 4) ^ 2 = p ^ 2 + 4 := Real.sq_sqrt (by positivity)
  rw [hτ]
  linear_combination hs2 / 4

private theorem log_neg_tau_eq (p σ τ : ℝ)
    (hσ : σ = (p + √(p ^ 2 + 4)) / 2) (hτ : τ = (p - √(p ^ 2 + 4)) / 2) :
    Real.log (-τ) = -Real.log σ := by
  have hστ := binet_consts_mul p σ τ hσ hτ
  have h1 : (-τ) * σ = 1 := by linarith
  have h : -τ = σ⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [h, Real.log_inv]

private theorem binet_add_eq_add (W : ℤ → ℝ) (p σ τ : ℝ)
    (hW : ∀ j : ℤ, W (j + 2) = p * W (j + 1) + W j)
    (hσ : σ = (p + √(p ^ 2 + 4)) / 2) (hτ : τ = (p - √(p ^ 2 + 4)) / 2) (j : ℤ) :
    (W 1 - W 0 * τ) * σ ^ j + (W 1 - W 0 * σ) * τ ^ j = W (j + 1) + W (j - 1) := by
  have hsum := binet_consts_sum p σ τ hσ hτ
  have hprod := binet_consts_mul p σ τ hσ hτ
  have hσ2 := sigma_sq p σ hσ
  have hτ2 := tau_sq p τ hτ
  have hσne : σ ≠ 0 := ne_of_gt (sigma_pos p σ hσ)
  have hτne : τ ≠ 0 := ne_of_lt (tau_neg p τ hτ)
  let U : ℤ → ℝ := fun k => (W 1 - W 0 * τ) * σ ^ k + (W 1 - W 0 * σ) * τ ^ k
  let V : ℤ → ℝ := fun k => W (k + 1) + W (k - 1)
  have hU : ∀ k : ℤ, U (k + 2) = p * U (k + 1) + U k := by
    intro k
    have eσ1 : σ ^ (k + 1) = σ ^ k * σ := zpow_add_one₀ hσne k
    have eτ1 : τ ^ (k + 1) = τ ^ k * τ := zpow_add_one₀ hτne k
    have eσ2 : σ ^ (k + 2) = σ ^ (k + 1) * σ := by
      have h := zpow_add_one₀ hσne (k + 1)
      rwa [show k + 1 + 1 = k + 2 by omega] at h
    have eτ2 : τ ^ (k + 2) = τ ^ (k + 1) * τ := by
      have h := zpow_add_one₀ hτne (k + 1)
      rwa [show k + 1 + 1 = k + 2 by omega] at h
    simp only [U]
    linear_combination (W 1 - W 0 * τ) * eσ2 + (W 1 - W 0 * σ) * eτ2 +
      ((W 1 - W 0 * τ) * σ - p * (W 1 - W 0 * τ)) * eσ1 +
      ((W 1 - W 0 * σ) * τ - p * (W 1 - W 0 * σ)) * eτ1 +
      ((W 1 - W 0 * τ) * σ ^ k) * hσ2 + ((W 1 - W 0 * σ) * τ ^ k) * hτ2
  have hV : ∀ k : ℤ, V (k + 2) = p * V (k + 1) + V k := by
    intro k
    have hw1 : W (k + 1 + 2) = p * W (k + 1 + 1) + W (k + 1) := hW (k + 1)
    have hw2 : W (k + 1) = p * W k + W (k - 1) := by
      have h := hW (k - 1)
      rwa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h
    simp only [V, show k + 2 + 1 = k + 1 + 2 by omega, show k + 2 - 1 = k + 1 by omega,
      show k + 1 - 1 = k by omega]
    linear_combination hw1 + hw2
  have hUV0 : U 0 = V 0 := by
    have hw : W 1 = p * W 0 + W (-1) := by
      have h := hW (-1)
      rwa [show (-1 : ℤ) + 2 = 1 by decide, show (-1 : ℤ) + 1 = 0 by decide] at h
    have hsumW : W 0 * (σ + τ) = W 0 * p := by rw [hsum]
    simp only [U, V, zpow_zero, zero_add, zero_sub]
    linear_combination hw - hsumW
  have hUV1 : U 1 = V 1 := by
    have hw : W 2 = p * W 1 + W 0 := by
      have h := hW 0
      rwa [show (0 : ℤ) + 2 = 2 by decide, show (0 : ℤ) + 1 = 1 by decide] at h
    simp only [U, V, zpow_one, show (1 : ℤ) + 1 = 2 by decide,
      show (1 : ℤ) - 1 = 0 by decide]
    linear_combination W 1 * hsum - 2 * W 0 * hprod - hw
  have hzero : ∀ k : ℤ, U k = V k ∧ U (k + 1) = V (k + 1) := by
    intro k
    refine Int.inductionOn' (motive := fun i ↦ U i = V i ∧ U (i + 1) = V (i + 1)) k 0
      ⟨hUV0, hUV1⟩ ?_ ?_
    · intro i _ ih
      refine ⟨ih.2, ?_⟩
      have h := hU i
      have h' := hV i
      rw [show i + 1 + 1 = i + 2 by omega, h, h', ih.1, ih.2]
    · intro i _ ih
      have h := hU (i - 1)
      have h' := hV (i - 1)
      rw [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega] at h h'
      rw [ih.1, ih.2] at h
      refine ⟨by linear_combination h' - h, ?_⟩
      simpa only [show i - 1 + 1 = i by omega] using ih.1
  simpa only [U, V] using (hzero j).1

/-- **Real part of the derivative of the generalized Fibonacci function at integers.** Let $p$
be a real number and let $W : \mathbb{Z} \to \mathbb{R}$ satisfy $W_{j+2} = p W_{j+1} + W_j$ for
every integer $j$. Put $\delta = \sqrt{p^2 + 4}$, $\sigma = (p + \delta)/2$,
$\tau = (p - \delta)/2$, $A = W_1 - W_0 \tau$ and $B = W_1 - W_0 \sigma$. For an integer $m$,
define $w : \mathbb{R} \to \mathbb{C}$ by

$$
w(x) = \frac{A \sigma^x - B (-\tau)^x e^{i \pi (2m + 1) x}}{\delta}.
$$

Then for every integer $j$, $\operatorname{Re} w'(j) = (W_{j+1} + W_{j-1}) \ln \sigma / \delta$.

Since $\tau < 0$, $w(x)$ is $(A \sigma^x - B \tau^x)/\delta$ with $\tau^x$ read on the branch
$(-\tau)^x e^{i \pi (2m + 1) x}$; this is the generalized Fibonacci function of the journal text.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Theorem 15
(`jis-2024-24.6.2-thm-15`). -/
public theorem generalizedFibonacci_function_deriv_re
    (W : ℤ → ℝ) (p : ℝ) (hW : ∀ j : ℤ, W (j + 2) = p * W (j + 1) + W j) (σ τ : ℝ)
    (hσ : σ = (p + √(p ^ 2 + 4)) / 2) (hτ : τ = (p - √(p ^ 2 + 4)) / 2) (m j : ℤ) :
    (deriv (fun x : ℝ => ((((W 1 - W 0 * τ) * σ ^ x : ℝ) : ℂ) -
        ((W 1 - W 0 * σ : ℝ) : ℂ) * (((-τ) ^ x : ℝ) : ℂ) *
          Complex.exp (Real.pi * (2 * m + 1) * x * Complex.I)) / (√(p ^ 2 + 4) : ℝ))
      (j : ℝ)).re =
      (W (j + 1) + W (j - 1)) / √(p ^ 2 + 4) * Real.log σ
    := by
  have hσpos : 0 < σ := sigma_pos p σ hσ
  have hτneg : τ < 0 := tau_neg p τ hτ
  have hlog : Real.log (-τ) = -Real.log σ := log_neg_tau_eq p σ τ hσ hτ
  have hBinet : (W 1 - W 0 * τ) * σ ^ j + (W 1 - W 0 * σ) * τ ^ j
      = W (j + 1) + W (j - 1) := binet_add_eq_add W p σ τ hW hσ hτ j
  have hA : HasDerivAt (fun x : ℝ => ((((W 1 - W 0 * τ) * σ ^ x : ℝ)) : ℂ))
      ((((W 1 - W 0 * τ) * (σ ^ (j : ℝ) * Real.log σ) : ℝ)) : ℂ) (j : ℝ) := by
    have h := (Real.hasStrictDerivAt_const_rpow hσpos
      (j : ℝ)).hasDerivAt.ofReal_comp.const_mul ((((W 1 - W 0 * τ) : ℝ)) : ℂ)
    simpa only [Complex.ofReal_mul] using h
  have hB : HasDerivAt
      (fun x : ℝ => ((W 1 - W 0 * σ : ℝ) : ℂ) * (((-τ) ^ x : ℝ) : ℂ) *
        Complex.exp (Real.pi * (2 * m + 1) * x * Complex.I))
      (((W 1 - W 0 * σ : ℝ) : ℂ) * ((((-τ) ^ (j : ℝ) : ℝ) : ℂ) *
        Complex.exp (Real.pi * (2 * m + 1) * (j : ℝ) * Complex.I) *
        (Real.pi * (2 * m + 1) * Complex.I + Real.log (-τ)))) (j : ℝ) := by
    have h := (hasDerivAt_neg_rpow_branch τ hτneg m (j : ℝ)).const_mul
      (((W 1 - W 0 * σ : ℝ)) : ℂ)
    simpa only [mul_assoc] using h
  have hmain : HasDerivAt (fun x : ℝ => ((((W 1 - W 0 * τ) * σ ^ x : ℝ) : ℂ) -
        ((W 1 - W 0 * σ : ℝ) : ℂ) * (((-τ) ^ x : ℝ) : ℂ) *
          Complex.exp (Real.pi * (2 * m + 1) * x * Complex.I)) / (√(p ^ 2 + 4) : ℝ))
      ((((((W 1 - W 0 * τ) * (σ ^ (j : ℝ) * Real.log σ) : ℝ)) : ℂ) -
        ((W 1 - W 0 * σ : ℝ) : ℂ) * ((((-τ) ^ (j : ℝ) : ℝ) : ℂ) *
          Complex.exp (Real.pi * (2 * m + 1) * (j : ℝ) * Complex.I) *
          (Real.pi * (2 * m + 1) * Complex.I + Real.log (-τ)))) /
        ((√(p ^ 2 + 4) : ℝ) : ℂ)) (j : ℝ) := by
    have h := (hA.sub hB).div_const ((√(p ^ 2 + 4) : ℝ) : ℂ)
    simpa only [Pi.sub_apply] using h
  have hderiv := hmain.deriv
  rw [hderiv]
  have hexp : Complex.exp (Real.pi * (2 * m + 1) * (j : ℝ) * Complex.I)
      = (-1 : ℂ) ^ ((2 * m + 1) * j) := by
    have harg : (Real.pi * (2 * m + 1) * (j : ℝ) * Complex.I : ℂ)
        = (((2 * m + 1) * j : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hXE : (((-τ) ^ j : ℝ) : ℂ) * (-1 : ℂ) ^ ((2 * m + 1) * j)
      = ((τ ^ j : ℝ) : ℂ) := by
    have hneg : (((-τ : ℝ)) : ℂ) * -1 = (τ : ℂ) := by
      rw [Complex.ofReal_neg]
      ring
    rw [zpow_mul, Odd.neg_one_zpow hodd, Complex.ofReal_zpow, ← mul_zpow, hneg,
      ← Complex.ofReal_zpow]
  have hC : (Real.pi * (2 * m + 1) : ℂ)
      = (((Real.pi * (2 * m + 1) : ℝ)) : ℂ) := by
    push_cast
    ring
  simp only [Real.rpow_intCast]
  rw [hexp, hXE, hC, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero,
    add_zero, zero_add]
  linear_combination (Real.log σ * (√(p ^ 2 + 4))⁻¹) * hBinet -
    ((W 1 - W 0 * σ) * τ ^ j * (√(p ^ 2 + 4))⁻¹) * hlog

end MetaMathlibExt
