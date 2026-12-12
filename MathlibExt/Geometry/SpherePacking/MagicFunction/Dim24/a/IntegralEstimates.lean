/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/a/Schwartz/Basic.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking` and `SpherePacking.ForMathlib` into
`MathlibExt`; adapted to dimension 24 and weight -8 (the kernel `φ` of Cohn,
Kumar, Miller, Radchenko and Viazovska in place of Viazovska's `φ₀`); split the source file into
several files; adapted the proofs to the current Mathlib API and replaced helpers by Mathlib or
ATLAS declarations.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.a.Basic
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.IntegralEstimates

/-! # Estimates for the contour integrals of the 24-dimensional eigenfunction `a`

Bounds and Schwartz-type decay estimates for the scalar integrals `I₂₄₁'`, `I₂₄₂'`, `I₂₄₄'` and
`I₂₄₆'`, and the inversion change of variables `t ↦ 1/t` for `I₂₄₁'` and `I₂₄₃'`. These are the
estimates of [CKMRV, Lemma 2.1]: the main input about the kernel is the decay
`φ(z) = O(e^{-2π Im z})` for `Im z > 1/2` [CKMRV, (2.1)], and the polynomial weights `(z ± 1)¹⁰`
are bounded on the segments. The generic real-analysis lemmas are those of the 8-dimensional
construction.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped Topology
open Complex Real Set MeasureTheory Filter intervalIntegral
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
open MathlibExt.Geometry.SpherePacking.MagicFunction.a.IntegralEstimates
  (decay_of_iteratedDeriv_eq_integral_pow_mul decay_of_bounding_uniform_norm_iteratedDeriv
    iteratedDeriv_eq_setIntegral_pow_mul_of_uniform_bound_ball_one)

namespace a.IntegralEstimates.I24Common

/-- `‖(t + i)¹⁰‖ ≤ 32` for `t ∈ (0, 1)`. -/
private lemma norm_ofReal_add_I_pow_ten_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖((t : ℂ) + I) ^ 10‖ ≤ 32 := by
  have h : ‖(t : ℂ) + I‖ ^ 2 = t ^ 2 + 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simpa using Complex.normSq_add_mul_I t 1
  have h2 : t ^ 2 + 1 ≤ 2 := by nlinarith [ht.1, ht.2]
  rw [norm_pow, show (10 : ℕ) = 2 * 5 from rfl, pow_mul, h]
  calc (t ^ 2 + 1) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by positivity) h2 5
    _ = 32 := by norm_num

/-- `‖(-t + i)¹⁰‖ ≤ 32` for `t ∈ (0, 1)`. -/
private lemma norm_neg_ofReal_add_I_pow_ten_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖(-(t : ℂ) + I) ^ 10‖ ≤ 32 := by
  have h : ‖-(t : ℂ) + I‖ ^ 2 = t ^ 2 + 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simpa using Complex.normSq_add_mul_I (-t) 1
  have h2 : t ^ 2 + 1 ≤ 2 := by nlinarith [ht.1, ht.2]
  rw [norm_pow, show (10 : ℕ) = 2 * 5 from rfl, pow_mul, h]
  calc (t ^ 2 + 1) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by positivity) h2 5
    _ = 32 := by norm_num

/-- Let $g : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ and $m : \mathbb{R} \to \mathbb{C}$. If
$\lvert g(r, t)\rvert \le 32\,\lvert \varphi(m(t))\rvert\,e^{-\pi r}$ for all real $r$ and
$t \in (0, 1)$, and $\operatorname{Im} m(t) > 1/2$ for all $t \in (0, 1)$, then there is $C_0 > 0$
with $\lvert g(r, t)\rvert \le 2 C_0\,e^{-\pi}\,e^{-\pi r}$ for all real $r$ and $t \in (0, 1)$.
Here $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma g_norm_bound_uniform_of {g : ℝ → ℝ → ℂ} {mob : ℝ → ℂ}
    (haux : ∀ r : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, ‖g r t‖ ≤ ‖φ₂₄'' (mob t)‖ * 32 * rexp (-π * r))
    (hmob_im : ∀ t ∈ Ioo (0 : ℝ) 1, (1 / 2 : ℝ) < (mob t).im) :
    ∃ C₀ > 0, ∀ r : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pos_norm_φ₂₄''_le
  refine ⟨16 * C₀, by positivity, fun r t ht ↦ (haux r t ht).trans ?_⟩
  have hφ := norm_φ₂₄''_le_mul_exp_neg_pi hC₀_pos.le hC₀ (hmob_im t ht)
  have he : 0 ≤ rexp (-π * r) := (Real.exp_pos _).le
  calc ‖φ₂₄'' (mob t)‖ * 32 * rexp (-π * r) ≤ C₀ * rexp (-π) * 32 * rexp (-π * r) := by
        gcongr
    _ = 16 * C₀ * rexp (-π) * 2 * rexp (-π * r) := by ring

/-- For real $a$, $\lvert e^{\pi i a}\rvert = 1$. -/
public lemma norm_cexp_pi_I_mul (a : ℝ) : ‖cexp (π * I * a)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- `‖exp(-π i a)‖ = 1` for real `a`. -/
private lemma norm_cexp_neg_pi_I_mul (a : ℝ) : ‖cexp (-π * I * a)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- `‖exp(π i a b)‖ = 1` for real `a`, `b`. -/
private lemma norm_cexp_pi_I_mul_mul (a b : ℝ) : ‖cexp (π * I * a * b)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- `‖exp(-π i a b)‖ = 1` for real `a`, `b`. -/
private lemma norm_cexp_neg_pi_I_mul_mul (a b : ℝ) : ‖cexp (-π * I * a * b)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- `‖exp(-π a)‖ = exp(-π a)` for real `a`. -/
private lemma norm_cexp_neg_pi_mul (a : ℝ) : ‖cexp (-π * a : ℂ)‖ = rexp (-π * a) := by
  rw [Complex.norm_exp]; simp

end a.IntegralEstimates.I24Common

namespace a.IntegralEstimates.I₂

open a.RealIntegrands a.ComplexIntegrands I24Common

/-- The integrand on $(0, 1)$ whose integral is the contour piece `I₂₄₂'`: for real $r$ and $t$,

$$g(r, t) = \varphi(-1/(t + i))\,(t + i)^{10}\,e^{-\pi i r}\,e^{\pi i r t}\,e^{-\pi r},$$

where $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
@[expose] public noncomputable def g (r t : ℝ) : ℂ :=
  φ₂₄'' (-1 / (t + I)) * (t + I) ^ 10 * cexp (-π * I * r) * cexp (π * I * r * t) * cexp (-π * r)

/-- Rewrite `I₂₄₂' r` as a set integral of `g r` over `Ioo (0, 1)`. -/
private lemma I₂₄₂'_eq_integral_g_Ioo (r : ℝ) : I₂₄₂' r = ∫ t in Ioo (0 : ℝ) 1, g r t := by
  simp [I₂₄₂'_eq, intervalIntegral.integral_of_le zero_le_one, g, integral_Ioc_eq_integral_Ioo]

/-- There is $C_0 > 0$ with $\lvert g(r, t)\rvert \le 2 C_0\,e^{-\pi}\,e^{-\pi r}$ for all real
$r$ and $t \in (0, 1)$, where
$g(r, t) = \varphi(-1/(t + i))\,(t + i)^{10}\,e^{-\pi i r}\,e^{\pi i r t}\,e^{-\pi r}$ (`I₂.g`)
and $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma g_norm_bound_uniform :
    ∃ C₀ > 0, ∀ r : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r) :=
  g_norm_bound_uniform_of (fun r t ht => by
    rw [g, norm_mul, norm_mul, norm_mul, norm_mul, norm_cexp_neg_pi_I_mul,
      norm_cexp_pi_I_mul_mul, norm_cexp_neg_pi_mul, mul_one, mul_one]
    gcongr
    exact norm_ofReal_add_I_pow_ten_le ht)
    MagicFunction.a.IntegralEstimates.I₂.im_parametrisation_lower

/-- Schwartz-type decay of the contour piece $I_2'$ (`I₂₄₂'`) on $[0, \infty)$: for all
$k, n \in \mathbb{N}$ there is $C$ with $x^k\,\lVert D^n I_2'(x)\rVert \le C$ for every real
$x \ge 0$, where $D^n$ is the $n$-th iterated (Fréchet) derivative. -/
public theorem decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂₄₂' x‖ ≤ C :=
  decay_of_iteratedDeriv_eq_integral_pow_mul
    g_norm_bound_uniform MagicFunction.a.IntegralEstimates.I₂.coeff_norm_le
    (fun n => iteratedDeriv_eq_setIntegral_pow_mul_of_uniform_bound_ball_one
      (I := I₂₄₂') (coeff := MagicFunction.a.IntegralEstimates.I₂.coeff) (g := g)
      (A := fun t => φ₂₄'' (-1 / (t + I)) * (t + I) ^ 10)
      (hI := I₂₄₂'_eq_integral_g_Ioo)
      (hcoeff_cont := MagicFunction.a.IntegralEstimates.I₂.continuous_coeff)
      (hg_cont := fun r => by
        refine ((Φ₂_contDiffOn (r := r)).continuousOn.mono
          fun _ hx => mem_Icc_of_Ioo hx).congr fun t ht => ?_
        have hz : z₂' t = (-1 : ℂ) + t + I := z₂'_eq_of_mem (mem_Icc_of_Ioo ht)
        have hexp' : cexp (π * I * r * (z₂' t : ℂ)) =
            cexp (-π * I * r) * cexp (π * I * r * t) * cexp (-π * r : ℂ) := by
          rw [show π * I * r * (z₂' t : ℂ) =
              (-π * I * r : ℂ) + (π * I * r * t : ℂ) + (-π * r : ℂ) by
            rw [hz]; ring_nf; rw [I_sq]; ring, Complex.exp_add, Complex.exp_add]
        simp [Φ₂, Φ₂', Φ₁', g, show z₂' t + 1 = t + I by simp [hz, add_left_comm, add_comm],
          hexp']
        ac_rfl)
      (hg_bound := g_norm_bound_uniform)
      (hcoeff := MagicFunction.a.IntegralEstimates.I₂.coeff_norm_le)
      (hg_repr := fun r t => by
        rw [MagicFunction.a.IntegralEstimates.I₂.exp_r_mul_coeff]; simp [g]; ring) n)

end a.IntegralEstimates.I₂

namespace a.IntegralEstimates.I₄

open a.RealIntegrands a.ComplexIntegrands I24Common

/-- The integrand on $(0, 1)$ whose integral is the contour piece `I₂₄₄'`: for real $r$ and $t$,

$$g(r, t) = -\varphi(-1/(-t + i))\,(-t + i)^{10}\,e^{\pi i r}\,e^{-\pi i r t}\,e^{-\pi r},$$

where $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
@[expose] public noncomputable def g : ℝ → ℝ → ℂ := fun r t ↦
  -1 * φ₂₄'' (-1 / (-t + I)) * (-t + I) ^ 10 * cexp (π * I * r) * cexp (-π * I * r * t) *
    cexp (-π * r)

/-- Rewrite `I₂₄₄' r` as a set integral of `g r` over `Ioo (0, 1)`. -/
private lemma I₂₄₄'_eq_integral_g_Ioo (r : ℝ) : I₂₄₄' r = ∫ t in Ioo (0 : ℝ) 1, g r t := by
  simp [I₂₄₄'_eq, intervalIntegral.integral_of_le zero_le_one, g, integral_Ioc_eq_integral_Ioo]

/-- There is $C_0 > 0$ with $\lvert g(r, t)\rvert \le 2 C_0\,e^{-\pi}\,e^{-\pi r}$ for all real
$r$ and $t \in (0, 1)$, where
$g(r, t) = -\varphi(-1/(-t + i))\,(-t + i)^{10}\,e^{\pi i r}\,e^{-\pi i r t}\,e^{-\pi r}$
(`I₄.g`) and $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma g_norm_bound_uniform :
    ∃ C₀ > 0, ∀ r : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r) :=
  g_norm_bound_uniform_of (fun r t ht => by
    rw [g, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_one, one_mul,
      norm_cexp_pi_I_mul, norm_cexp_neg_pi_I_mul_mul, norm_cexp_neg_pi_mul, mul_one, mul_one]
    gcongr
    exact norm_neg_ofReal_add_I_pow_ten_le ht)
    MagicFunction.a.IntegralEstimates.I₄.im_parametrisation_lower

/-- Schwartz-type decay of the contour piece $I_4'$ (`I₂₄₄'`) on $[0, \infty)$: for all
$k, n \in \mathbb{N}$ there is $C$ with $x^k\,\lVert D^n I_4'(x)\rVert \le C$ for every real
$x \ge 0$, where $D^n$ is the $n$-th iterated (Fréchet) derivative. -/
public theorem decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂₄₄' x‖ ≤ C :=
  decay_of_iteratedDeriv_eq_integral_pow_mul
    g_norm_bound_uniform MagicFunction.a.IntegralEstimates.I₄.coeff_norm_le
    (fun n => iteratedDeriv_eq_setIntegral_pow_mul_of_uniform_bound_ball_one
      (I := I₂₄₄') (coeff := MagicFunction.a.IntegralEstimates.I₄.coeff) (g := g)
      (A := fun t : ℝ => (-1 : ℂ) * φ₂₄'' (-1 / (-t + I)) * (-t + I) ^ 10)
      (hI := I₂₄₄'_eq_integral_g_Ioo) (hg_cont := fun r => by
        refine ((Φ₄_contDiffOn (r := r)).continuousOn.mono
          fun _ hx => mem_Icc_of_Ioo hx).congr fun t ht => ?_
        have hz : z₄' t = (1 : ℂ) - t + I := z₄'_eq_of_mem (mem_Icc_of_Ioo ht)
        have hz_coeff : (π * I : ℂ) * (z₄' t : ℂ) =
            MagicFunction.a.IntegralEstimates.I₄.coeff t := by
          simp [MagicFunction.a.IntegralEstimates.I₄.coeff,
            MagicFunction.a.IntegralEstimates.I24Common.coeff, hz, sub_eq_add_neg, mul_add,
            mul_assoc, add_left_comm, add_comm]
        simp [Φ₄, Φ₄', Φ₃', g,
          show z₄' t - 1 = (-t : ℂ) + I by simp [hz, sub_eq_add_neg, add_assoc, add_comm],
          show cexp (π * I * r * (z₄' t : ℂ)) =
              cexp (π * I * r) * cexp (-π * I * r * t) * cexp (-π * r : ℂ) by
            simpa [mul_assoc, show (r : ℂ) * MagicFunction.a.IntegralEstimates.I₄.coeff t =
                (π * I * r : ℂ) * (z₄' t : ℂ) by rw [← hz_coeff]; ring] using
              MagicFunction.a.IntegralEstimates.I₄.exp_r_mul_coeff (r := r) (t := t)]
        ac_rfl)
      (hcoeff_cont := MagicFunction.a.IntegralEstimates.I24Common.continuous_coeff
        (continuous_const.sub Complex.continuous_ofReal))
      (hg_bound := g_norm_bound_uniform)
      (hcoeff := MagicFunction.a.IntegralEstimates.I₄.coeff_norm_le)
      (hg_repr := fun r t => by
        rw [MagicFunction.a.IntegralEstimates.I₄.exp_r_mul_coeff]; simp [g]; ring) n)

end a.IntegralEstimates.I₄

namespace a.IntegralEstimates.I₃

noncomputable section

/-- The integrand on $[1, \infty)$ obtained from the contour piece `I₂₄₃'` by the substitution
$t = 1/s$: for real $r$ and $s$, $g(r, s) = -i\,\varphi(i s)\,s^{-12}\,e^{\pi i r}\,e^{-\pi r/s}$,
where $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`) and division by
$0$ gives $0$. -/
@[expose] public def g : ℝ → ℝ → ℂ := fun r s ↦ -I
  * φ₂₄'' (I * s) * (s ^ (-12 : ℤ)) * cexp (π * I * r) * cexp (-π * r / s)

/-- The identity for the substitution $t = 1/s$ in the integrands of the contour pieces `I₂₄₁'`,
`I₂₄₃'` and `I₂₄₅'`: for real $t > 0$, real $r$ and $c \in \mathbb{C}$, the product
$-i\,\varphi(-1/(i t))\,t^{10}\,c\,e^{-\pi r t}$ equals $\lvert -1/t^2 \rvert$ times
$-i\,\varphi(i \cdot (1/t))\,(1/t)^{-12}\,c\,e^{-\pi r/(1/t)}$, where $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma inv_integrand_eq_integrand {t : ℝ} (ht₀ : 0 < t) (r : ℝ) (phase : ℂ) :
    (-I : ℂ) * φ₂₄'' (-1 / (I * t)) * t ^ 10 * phase * cexp (-π * r * t) =
      |(-1 / t ^ 2)| •
        ((-I : ℂ) * φ₂₄'' (I * (1 / t)) * (1 / t) ^ (-12 : ℤ) * phase *
          cexp (-π * r / (1 / t))) := by
  have ht : (t : ℂ) ≠ 0 := mod_cast ht₀.ne'
  have h1 : (-1 / (I * t) : ℂ) = I * (1 / t) := by
    rw [div_mul_eq_div_div_swap, div_I, mul_one_div]; ring
  have h2 : ((-π : ℂ) * r / (1 / t)) = -π * r * t := by field_simp
  have h3 : |(-1 / t ^ 2)| = 1 / t ^ 2 := by
    rw [abs_of_nonpos (by rw [neg_div]; exact neg_nonpos.2 (by positivity))]; ring
  have h4 : ((1 : ℂ) / t) ^ (-12 : ℤ) = (t : ℂ) ^ 12 := by
    rw [one_div, inv_zpow', neg_neg]; norm_cast
  rw [h1, h2, h3, h4, Complex.real_smul]
  push_cast
  field_simp

/-- For real $r$ and $s \ge 1$, $\lvert g(r, s)\rvert \le \lvert \varphi(i s)\rvert\,e^{-\pi r/s}$,
where $g(r, s) = -i\,\varphi(i s)\,s^{-12}\,e^{\pi i r}\,e^{-\pi r/s}$ (`I₃.g`) and $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma norm_g_le (r : ℝ) :
    ∀ x ∈ Ici 1, ‖g r x‖ ≤ ‖φ₂₄'' (I * ↑x)‖ * rexp (-π * r / x) := fun s hs => by
  have hs1 : (1 : ℝ) ≤ s := hs
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hz : ‖(s : ℂ) ^ (-12 : ℤ)‖ ≤ 1 := by
    rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hs0.le, zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ hs1 (by norm_num))
  have he : ‖cexp (-π * r / s : ℂ)‖ = rexp (-π * r / s) := by
    rw [show (-π * r / s : ℂ) = ((-π * r / s : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp,
      Complex.ofReal_re]
  have hp : ‖cexp (π * I * r)‖ = 1 := I24Common.norm_cexp_pi_I_mul r
  rw [g, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_I, one_mul, he, hp, mul_one]
  calc ‖φ₂₄'' (I * s)‖ * ‖(s : ℂ) ^ (-12 : ℤ)‖ * rexp (-π * r / s)
      ≤ ‖φ₂₄'' (I * s)‖ * 1 * rexp (-π * r / s) := by gcongr
    _ = _ := by ring

end

end a.IntegralEstimates.I₃

namespace a.IntegralEstimates.I₁

noncomputable section

/-- The integrand on $[1, \infty)$ obtained from the contour piece `I₂₄₁'` by the substitution
$t = 1/s$: for real $r$ and $s$, $g(r, s) = -i\,\varphi(i s)\,s^{-12}\,e^{-\pi i r}\,e^{-\pi r/s}$,
where $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`) and division by
$0$ gives $0$. -/
@[expose] public def g : ℝ → ℝ → ℂ := fun r s ↦
  -I * φ₂₄'' (I * s) * (s ^ (-12 : ℤ)) * cexp (-π * I * r) * cexp (-π * r / s)

lemma Reconciling_Change_of_Variables (r : ℝ) :
    I₂₄₁' r = ∫ t in Ioc 0 1, |(-1 / t ^ 2)| • (g r (1 / t)) := by
  simp only [I₂₄₁'_eq_Ioc, g]
  refine setIntegral_congr_ae₀ nullMeasurableSet_Ioc (ae_of_all _ fun t ht => ?_)
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (I₃.inv_integrand_eq_integrand (t := t) ht.1 r (cexp (-π * I * r)))

/-- For $r \in \mathbb{R}$, the contour piece $I_1'(r)$ (`I₂₄₁'`) equals
$\int_1^\infty g(r, s)\,ds$, where $g(r, s) = -i\,\varphi(i s)\,s^{-12}\,e^{-\pi i r}\,e^{-\pi r/s}$
(`I₁.g`) and $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public theorem Complete_Change_of_Variables (r : ℝ) :
    I₂₄₁' r = ∫ s in Ici (1 : ℝ), (g r s) :=
  (Reconciling_Change_of_Variables (r := r)).trans <| by
    simpa using
      (SpherePacking.Integration.InvChangeOfVariables.integral_Ici_one_eq_integral_abs_deriv_smul
        (g := g r)).symm

end

end a.IntegralEstimates.I₁

namespace a.Schwartz.I1Decay

noncomputable section

open SpherePacking.Integration (μIciOne)
open a.IntegralEstimates.I₁
open MathlibExt.Geometry.SpherePacking.MagicFunction.a.Schwartz.I1Decay (integrable_exp_neg_two_pi
  exp_neg_pi_mul_div_le_exp_pi_abs xpow_integral_le_of_Cpow)

/-- The integrand of the $n$-th derivative of the contour piece `I₂₄₁'`: for $n \in \mathbb{N}$ and
real $r$, $s$, $g_n(r, s) = \bigl(-\pi (i + 1/s)\bigr)^n\,g(r, s)$, where
$g(r, s) = -i\,\varphi(i s)\,s^{-12}\,e^{-\pi i r}\,e^{-\pi r/s}$ (`I₁.g`), $\varphi$ is the kernel
`φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`) and division by $0$ gives $0$. -/
@[expose] public def gN (n : ℕ) (r s : ℝ) : ℂ :=
  (MagicFunction.a.Schwartz.I1Decay.coeff s) ^ n * g r s

/-- A constant $C_\varphi$, chosen by `exists_pos_norm_φ₂₄''_le`, with $C_\varphi > 0$ and
$\lvert \varphi(z)\rvert \le C_\varphi\,e^{-2\pi \operatorname{Im} z}$ for every $z \in \mathbb{C}$
with $\operatorname{Im} z > 1/2$, where $\varphi$ is the kernel `φ₂₄` extended by $0$ outside
$\mathbb{H}$ (`φ₂₄''`). -/
public noncomputable def Cφ : ℝ := exists_pos_norm_φ₂₄''_le.choose

/-- The constant $C_\varphi$ (`Cφ`) is positive. -/
public lemma Cφ_pos : 0 < Cφ := exists_pos_norm_φ₂₄''_le.choose_spec.1

/-- For real $s \ge 1$, $\lvert \varphi(i s)\rvert \le C_\varphi\,e^{-2\pi s}$, where $C_\varphi$ is
the constant `Cφ` and $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$
(`φ₂₄''`). -/
public lemma norm_φ₂₄''_I_mul_le (s : ℝ) (hs : 1 ≤ s) :
    ‖φ₂₄'' (I * (s : ℂ))‖ ≤ Cφ * rexp (-2 * π * s) := by
  have h := exists_pos_norm_φ₂₄''_le.choose_spec.2 (I * s) (by simp; linarith)
  simp only [Complex.mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
    zero_add] at h
  exact h

lemma g_norm_bound (r s : ℝ) (hs : s ∈ Ici (1 : ℝ)) :
    ‖g r s‖ ≤ Cφ * rexp (-2 * π * s) * rexp (-π * r / s) := by
  have hnorm : ‖a.IntegralEstimates.I₃.g r s‖ = ‖g r s‖ := by
    let A : ℂ := (-I) * φ₂₄'' (I * s) * (s ^ (-12 : ℤ)) * cexp (-π * r / s)
    rw [show a.IntegralEstimates.I₃.g r s = A * cexp (π * I * r) by
        simp [a.IntegralEstimates.I₃.g, A, mul_left_comm, mul_comm],
      show g r s = A * cexp (-π * I * r) by simp [g, A, mul_left_comm, mul_comm]]
    simp only [norm_mul, a.IntegralEstimates.I24Common.norm_cexp_pi_I_mul,
      a.IntegralEstimates.I24Common.norm_cexp_neg_pi_I_mul]
  refine ((by simpa [hnorm] using
    a.IntegralEstimates.I₃.norm_g_le (r := r) s hs :
    ‖g r s‖ ≤ ‖φ₂₄'' (I * (s : ℂ))‖ * rexp (-π * r / s))).trans ?_
  gcongr; exact norm_φ₂₄''_I_mul_le (s := s) hs

lemma gN_norm_bound (n : ℕ) (r s : ℝ) (hs : s ∈ Ici (1 : ℝ)) :
    ‖gN n r s‖ ≤ (2 * π) ^ n * (Cφ * rexp (-2 * π * s) * rexp (-π * r / s)) := by
  simpa [gN, norm_pow, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
      (MagicFunction.a.Schwartz.I1Decay.coeff_norm_le (s := s) hs) n)
      (g_norm_bound (r := r) (s := s) hs) (norm_nonneg _) (by positivity)

/-- The function $s \mapsto \varphi(i s)$ is continuous on $[1, \infty)$, where $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma φ₂₄''_I_mul_continuousOn :
    ContinuousOn (fun s : ℝ ↦ φ₂₄'' (I * (s : ℂ))) (Ici (1 : ℝ)) :=
  (continuousOn_const.mul
    (a.RealIntegrands.Φ₆_contDiffOn (r := (0 : ℝ))).continuousOn :
    ContinuousOn (fun s : ℝ ↦ (-I) * a.RealIntegrands.Φ₆ (r := (0 : ℝ)) s)
      (Ici (1 : ℝ))).congr fun s hs => by
    simp [a.ComplexIntegrands.Φ₆', z₆'_eq_of_mem hs, ← mul_assoc, mul_comm]

/-- The function $s \mapsto s^{-12}$, with values in $\mathbb{C}$, is continuous on
$[1, \infty)$. -/
public lemma zpow_neg_twelve_continuousOn :
    ContinuousOn (fun s : ℝ ↦ (s : ℂ) ^ (-12 : ℤ)) (Ici (1 : ℝ)) :=
  Complex.continuous_ofReal.continuousOn.zpow₀ (-12 : ℤ) fun s hs =>
    Or.inl (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hs).ne')

/-- For $n \in \mathbb{N}$ and real $r$, the function $s \mapsto g_n(r, s)$ (`gN n r`, with
$g_n(r, s) = (-\pi (i + 1/s))^n\,g(r, s)$ for the integrand `I₁.g`) is almost everywhere strongly
measurable for Lebesgue measure restricted to $[1, \infty)$ (`μIciOne`). -/
public lemma gN_measurable (n : ℕ) (r : ℝ) : AEStronglyMeasurable (gN n r) μIciOne := by
  have hinv : ContinuousOn (fun s : ℝ ↦ (s : ℂ)⁻¹) (Ici (1 : ℝ)) :=
    Complex.continuous_ofReal.continuousOn.inv₀ fun s hs => by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) hs).ne'
  have hcoeff : ContinuousOn MagicFunction.a.Schwartz.I1Decay.coeff (Ici (1 : ℝ)) :=
    (continuousOn_const.mul (continuousOn_const.add hinv) :
      ContinuousOn (fun s : ℝ ↦ (-π : ℂ) * ((I : ℂ) + (s : ℂ)⁻¹)) (Ici (1 : ℝ))).congr
      fun s _ => by simp [MagicFunction.a.Schwartz.I1Decay.coeff, one_div]
  have hg : ContinuousOn (fun s : ℝ ↦ g r s) (Ici (1 : ℝ)) :=
    (((continuousOn_const.mul φ₂₄''_I_mul_continuousOn).mul zpow_neg_twelve_continuousOn).mul
      continuousOn_const).mul <| by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (continuousOn_const.mul hinv :
          ContinuousOn (fun s : ℝ ↦ ((-π : ℂ) * (r : ℂ)) * (s : ℂ)⁻¹) (Ici (1 : ℝ))).cexp
  simpa [SpherePacking.Integration.μIciOne] using
    ((by simpa [gN, Pi.mul_def, Pi.pow_def] using (hcoeff.pow n).mul hg :
      ContinuousOn (fun s : ℝ ↦ gN n r s) (Ici (1 : ℝ))).aestronglyMeasurable measurableSet_Ici)

/-- For $n \in \mathbb{N}$ and real $r$, the function $s \mapsto g_n(r, s)$ (`gN n r`, with
$g_n(r, s) = (-\pi (i + 1/s))^n\,g(r, s)$ for the integrand `I₁.g`) is integrable on $[1, \infty)$
for Lebesgue measure. -/
public lemma integrable_gN (n : ℕ) (r : ℝ) : Integrable (gN n r) μIciOne := by
  refine (integrable_exp_neg_two_pi.const_mul ((2 * π) ^ n * (Cφ * rexp (π * |r|)))).mono'
    (gN_measurable (n := n) (r := r)) ?_
  refine (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s hs => ?_
  refine (gN_norm_bound (n := n) (r := r) (s := s) hs).trans ?_
  have hExp : rexp (-π * r / s) ≤ rexp (π * |r|) :=
    exp_neg_pi_mul_div_le_exp_pi_abs (r := r) (s := s) hs
  have hmul := mul_le_mul_of_nonneg_left hExp (show 0 ≤ (2 * π) ^ n * (Cφ * rexp (-2 * π * s)) from
    mul_nonneg (by positivity) (mul_nonneg Cφ_pos.le (Real.exp_pos _).le))
  grind only

/-- For $n \in \mathbb{N}$ and real $r_0$, the function $r \mapsto \int_1^\infty g_n(r, s)\,ds$ has
derivative $\int_1^\infty g_{n+1}(r_0, s)\,ds$ at $r_0$, where
$g_n(r, s) = (-\pi (i + 1/s))^n\,g(r, s)$ (`gN`) for the integrand `I₁.g`. -/
public lemma hasDerivAt_integral_gN (n : ℕ) (r₀ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ s, gN n r s ∂μIciOne) (∫ s, gN (n + 1) r₀ s ∂μIciOne) r₀ := by
  let R : ℝ := |r₀| + 1
  let bound : ℝ → ℝ := fun s ↦ (2 * π) ^ (n + 1) * (Cφ * rexp (π * R)) * rexp (-(2 * π) * s)
  have hbound_int : Integrable bound μIciOne := by
    simpa [bound, mul_assoc, mul_left_comm, mul_comm] using
      integrable_exp_neg_two_pi.const_mul ((2 * π) ^ (n + 1) * (Cφ * rexp (π * R)))
  have h_bound :
      ∀ᵐ s ∂μIciOne, ∀ r ∈ Metric.ball r₀ (1 : ℝ), ‖gN (n + 1) r s‖ ≤ bound s := by
    refine (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s hs r hr => ?_
    refine (gN_norm_bound (n := n + 1) (r := r) (s := s) hs).trans ?_
    have hExp : rexp (-π * r / s) ≤ rexp (π * R) :=
      (exp_neg_pi_mul_div_le_exp_pi_abs (r := r) (s := s) hs).trans (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left
          (sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub _ _).trans
            ((Real.dist_eq _ _).symm.trans_le (Metric.mem_ball.1 hr).le))) Real.pi_pos.le))
    have hmul := mul_le_mul_of_nonneg_left hExp
      (show 0 ≤ (2 * π) ^ (n + 1) * (Cφ * rexp (-2 * π * s)) from
        mul_nonneg (by positivity) (mul_nonneg Cφ_pos.le (Real.exp_pos _).le))
    grind only
  simpa [SpherePacking.Integration.μIciOne] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μIciOne) (F := fun r s ↦ gN n r s) (x₀ := r₀) (s := Metric.ball r₀ (1 : ℝ))
      (hs := by simpa using Metric.ball_mem_nhds r₀ (by norm_num))
      (hF_meas := Filter.Eventually.of_forall fun r => gN_measurable (n := n) (r := r))
      (hF_int := integrable_gN (n := n) (r := r₀))
      (hF'_meas := gN_measurable (n := n + 1) (r := r₀))
      (h_bound := h_bound) (bound_integrable := hbound_int)
      (h_diff := (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s _ r _ => by
        have hg : HasDerivAt (fun r : ℝ ↦ g r s)
            (MagicFunction.a.Schwartz.I1Decay.coeff s * g r s) r := by
          simpa [g, show ∀ r : ℝ, cexp ((r : ℂ) * MagicFunction.a.Schwartz.I1Decay.coeff s) =
              cexp ((-π : ℂ) * I * (r : ℂ)) * cexp ((-π : ℂ) * (r : ℂ) / (s : ℂ)) from fun r => by
              rw [← Complex.exp_add]; congr 1; simp [MagicFunction.a.Schwartz.I1Decay.coeff]
              ring,
            mul_assoc, mul_left_comm, mul_comm]
            using MathlibExt.RadialSchwartz.hasDerivAt_mul_cexp_ofReal_mul_const
              (a := (-I) * φ₂₄'' (I * (s : ℂ)) * (s ^ (-12 : ℤ) : ℂ))
              (c := MagicFunction.a.Schwartz.I1Decay.coeff s) (x := r)
        simpa [gN, pow_succ, mul_assoc] using
          hg.const_mul (MagicFunction.a.Schwartz.I1Decay.coeff s ^ n))).2

lemma norm_iteratedDeriv_le (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n I₂₄₁' x‖ ≤
      ∫ s in Ici (1 : ℝ), (2 * π) ^ n * (Cφ * rexp (-2 * π * s) * rexp (-π * x / s)) := calc
    ‖iteratedDeriv n I₂₄₁' x‖ ≤ ∫ s in Ici (1 : ℝ), ‖gN n x s‖ := by
      have iteratedDeriv_eq_integral_gN :
          iteratedDeriv n I₂₄₁' = fun r : ℝ ↦ ∫ s, gN n r s ∂μIciOne := by
        induction n with
        | zero => funext r; simp [iteratedDeriv_zero, gN, μIciOne, Complete_Change_of_Variables]
        | succ n ih => funext r; simpa [iteratedDeriv_succ, ih] using
            (hasDerivAt_integral_gN (n := n) (r₀ := r)).deriv
      simpa [iteratedDeriv_eq_integral_gN, SpherePacking.Integration.μIciOne] using
        norm_integral_le_integral_norm (gN n x)
    _ ≤ _ := setIntegral_mono_on
        (by simpa [IntegrableOn, μIciOne] using (integrable_gN (n := n) (r := x)).norm)
        (by simpa [IntegrableOn, mul_assoc, mul_left_comm, mul_comm] using
          ((MagicFunction.a.IntegralEstimates.I₃.integrableOn_mul_exp_neg_two_pi_mul_exp_neg_pi_div
            (r := x) (C₀ := Cφ)).const_mul ((2 * π) ^ n)))
        measurableSet_Ici fun s hs => gN_norm_bound (n := n) (r := x) (s := s) hs

/-- Schwartz-type decay of the contour piece $I_1'$ (`I₂₄₁'`) on $[0, \infty)$: for all
$k, n \in \mathbb{N}$ there is $C$ with $x^k\,\lVert D^n I_1'(x)\rVert \le C$ for every real
$x \ge 0$, where $D^n$ is the $n$-th iterated (Fréchet) derivative. -/
public theorem decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂₄₁' x‖ ≤ C := fun k n => by
  obtain ⟨Cpow, hCpow⟩ :=
    MathlibExt.RadialSchwartz.exists_bound_pow_mul_exp_neg_mul (k := k) (b := 1) one_pos
  simp only [neg_one_mul] at hCpow
  let I : ℝ := ∫ s in Ici (1 : ℝ), s ^ k * rexp (-2 * π * s)
  refine ⟨(2 * π) ^ n * (Cφ * ((π ^ k)⁻¹ * Cpow) * I), fun x hx => ?_⟩
  calc
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂₄₁' x‖
        = x ^ k * ‖iteratedDeriv n I₂₄₁' x‖ := by
          simp [Real.norm_of_nonneg hx,
            norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ) (n := n) (f := I₂₄₁') (x := x)]
    _ ≤ x ^ k * (∫ s in Ici (1:ℝ), (2*π) ^ n * (Cφ * rexp (-2*π*s) * rexp (-π*x/s))) :=
        mul_le_mul_of_nonneg_left (norm_iteratedDeriv_le (n := n) (x := x)) (by positivity)
    _ = ((2*π) ^ n * Cφ) * (x ^ k * (∫ s in Ici (1:ℝ), rexp (-2*π*s) * rexp (-π*x/s))) := by
        rw [show (∫ s in Ici (1:ℝ), (2*π) ^ n * (Cφ * rexp (-2*π*s) * rexp (-π*x/s))) =
          ((2 * π) ^ n * Cφ) * (∫ s in Ici (1:ℝ), rexp (-2*π*s) * rexp (-π*x/s)) by
          simpa [mul_assoc, mul_left_comm, mul_comm] using MeasureTheory.integral_const_mul
            (μ := (volume : Measure ℝ).restrict (Ici (1 : ℝ))) ((2 * π) ^ n * Cφ)
            (fun s : ℝ ↦ rexp (-2 * π * s) * rexp (-π * x / s))]; ring
    _ ≤ ((2 * π) ^ n * Cφ) * (((π ^ k)⁻¹ * Cpow) * I) := mul_le_mul_of_nonneg_left
        (xpow_integral_le_of_Cpow (k := k) (Cpow := Cpow) hCpow x hx)
        (mul_nonneg (by positivity) Cφ_pos.le)
    _ = (2 * π) ^ n * (Cφ * ((π ^ k)⁻¹ * Cpow) * I) := by ring

end

end a.Schwartz.I1Decay

namespace a.IntegralEstimates.I₆

open SpherePacking.Integration (μIciOne)
open MathlibExt.Geometry.SpherePacking.MagicFunction.a.IntegralEstimates.I₆
  (integrableOn_B_const)

/-- The integrand on $[1, \infty)$ of the contour piece `I₂₄₆'`: for real $r$ and $t$,
$g(r, t) = i\,\varphi(i t)\,e^{-\pi r t}$, where $\varphi$ is the kernel `φ₂₄` extended by $0$
outside $\mathbb{H}$ (`φ₂₄''`). -/
@[expose] public noncomputable def g : ℝ → ℝ → ℂ := fun r t ↦
  I * φ₂₄'' (I * t) * cexp (-π * r * t)

/-- For $r \in \mathbb{R}$, the contour piece $I_6'(r)$ (`I₂₄₆'`) equals
$2 \int_{[1, \infty)} g(r, t)\,dt$ (a Lebesgue integral, $0$ when the integrand is not
integrable), where $g(r, t) = i\,\varphi(i t)\,e^{-\pi r t}$ (`I₆.g`) and $\varphi$ is the kernel
`φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma I₂₄₆'_eq_integral_g (r : ℝ) : I₂₄₆' r = 2 * ∫ t in Ici (1 : ℝ), g r t := by
  simp [I₂₄₆'_eq, g]

/-- The integrand of the $n$-th derivative of the contour piece `I₂₄₆'`: for $n \in \mathbb{N}$ and
real $r$, $t$, $g_n(r, t) = (-\pi t)^n\,g(r, t)$, where $g(r, t) = i\,\varphi(i t)\,e^{-\pi r t}$
(`I₆.g`) and $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
@[expose] public noncomputable def gN (n : ℕ) (r t : ℝ) : ℂ :=
  (MagicFunction.a.IntegralEstimates.I₆.coeff t) ^ n * g r t

/-- The function $t \mapsto \varphi(i t)$ on $\mathbb{R}$, where $\varphi$ is the kernel `φ₂₄`
extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`); it is the input of the shared integrand
`SpherePacking.Integration.SmoothIntegralIciOne.gN`. -/
public noncomputable abbrev hφ : ℝ → ℂ := fun t : ℝ ↦ φ₂₄'' (I * t)

/-- For $n \in \mathbb{N}$ and real $r$, $t$, the integrand
$g_n(r, t) = (-\pi t)^n\,i\,\varphi(i t)\, e^{-\pi r t}$ (`I₆.gN`) equals the shared integrand
`SpherePacking.Integration.SmoothIntegralIciOne.gN` for the function $t \mapsto \varphi(i t)$
(`hφ`), namely $(-\pi t)^n\,i\,\varphi(i t)\,e^{r \cdot (-\pi t)}$. -/
public lemma gN_eq_sharedGN (n : ℕ) (r t : ℝ) :
    gN n r t = SpherePacking.Integration.SmoothIntegralIciOne.gN (hf := hφ) n r t := by
  simp [gN, MagicFunction.a.IntegralEstimates.I₆.coeff,
    SpherePacking.Integration.SmoothIntegralIciOne.gN,
    SpherePacking.Integration.SmoothIntegralIciOne.g,
    SpherePacking.Integration.SmoothIntegralIciOne.coeff, g, hφ,
    mul_left_comm, mul_comm]

lemma coeff_norm_pow_of_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖MagicFunction.a.IntegralEstimates.I₆.coeff t‖ ^ n = (π * t) ^ n := by
  simp [MagicFunction.a.IntegralEstimates.I₆.coeff, abs_of_nonneg Real.pi_pos.le,
    abs_of_nonneg ht]

/-- For $n \in \mathbb{N}$ and real $r$, the function $t \mapsto g_n(r, t)$ (`gN n r`, with
$g_n(r, t) = (-\pi t)^n\,i\,\varphi(i t)\,e^{-\pi r t}$) is almost everywhere strongly measurable
for Lebesgue measure restricted to $[1, \infty)$ (`μIciOne`). -/
public lemma aestronglyMeasurable_gN (n : ℕ) (r : ℝ) :
    AEStronglyMeasurable (gN n r) μIciOne := by
  simpa [gN.eq_unfold, μIciOne, Pi.mul_def, Pi.pow_def] using ContinuousOn.aestronglyMeasurable
    (((by unfold MagicFunction.a.IntegralEstimates.I₆.coeff; fun_prop :
        Continuous MagicFunction.a.IntegralEstimates.I₆.coeff).pow n).continuousOn.mul
      ((a.RealIntegrands.Φ₆_contDiffOn (r := r)).continuousOn.congr fun t ht ↦ by
        dsimp [a.RealIntegrands.Φ₆, a.ComplexIntegrands.Φ₆', g]
        rw [z₆'_eq_of_mem ht, show (π : ℂ) * I * (r : ℂ) * (I * (t : ℂ)) = -π * r * t by
          ring_nf; simp [I_sq]]; ac_rfl))
    measurableSet_Ici

/-- There is $C_0 > 0$ with $\lvert g(r, t)\rvert \le C_0\,e^{-2\pi t}\,e^{-\pi r t}$ for all real
$r$ and $t \ge 1$, where $g(r, t) = i\,\varphi(i t)\,e^{-\pi r t}$ (`I₆.g`) and $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma g_norm_bound_uniform :
    ∃ C₀ > 0, ∀ r : ℝ, ∀ t ∈ Ici (1 : ℝ),
      ‖g r t‖ ≤ C₀ * rexp (-2 * π * t) * rexp (-π * r * t) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pos_norm_φ₂₄''_le
  refine ⟨C₀, hC₀_pos, fun r t ht ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ t := ht
  rw [show ‖g r t‖ = ‖φ₂₄'' (I * t)‖ * rexp (-π * r * t) by simp [g, norm_exp]]
  gcongr
  simpa using hC₀ (I * t) (by simp; linarith)

/-- For $n \in \mathbb{N}$ and real $r > -2$, the function $t \mapsto g_n(r, t)$ (`gN n r`, with
$g_n(r, t) = (-\pi t)^n\,i\,\varphi(i t)\,e^{-\pi r t}$) is integrable on $[1, \infty)$ for
Lebesgue measure. -/
public lemma integrable_gN (n : ℕ) (r : ℝ) (hr : -2 < r) : Integrable (gN n r) μIciOne := by
  obtain ⟨C₀, -, hC₀⟩ := g_norm_bound_uniform
  let bound : ℝ → ℝ := fun t ↦ (π ^ n) * (t ^ n * rexp (-(π * (r + 2)) * t)) * C₀
  have hbound_int : Integrable bound μIciOne := by
    simpa [bound, mul_assoc, mul_left_comm, mul_comm] using
      (show Integrable (fun t : ℝ ↦ t ^ n * rexp (-(π * (r + 2)) * t)) μIciOne by
        simpa [IntegrableOn, μIciOne] using
          MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := n)
            (b := π * (r + 2))
            (mul_pos Real.pi_pos (by linarith))).const_mul ((π ^ n) * C₀)
  refine Integrable.mono' hbound_int (aestronglyMeasurable_gN (n := n) (r := r)) <|
    (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun t ht ↦ ?_
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hcoeff : ‖MagicFunction.a.IntegralEstimates.I₆.coeff t‖ ^ n ≤ (π * t) ^ n := by
    simpa using (coeff_norm_pow_of_nonneg (n := n) (t := t) ht0).le
  calc ‖gN n r t‖ = ‖MagicFunction.a.IntegralEstimates.I₆.coeff t‖ ^ n * ‖g r t‖ := by
        simp [gN]
    _ ≤ (π * t) ^ n * (C₀ * rexp (-2 * π * t) * rexp (-π * r * t)) := by gcongr; exact hC₀ r t ht
    _ = bound t := by
      simp only [bound, mul_pow, ← show rexp (-2 * π * t) * rexp (-π * r * t) =
        rexp (-(π * (r + 2)) * t) by rw [← Real.exp_add]; ring_nf]; ring

private lemma hasDerivAt_integral_gN (n : ℕ) (r₀ : ℝ) (hr₀ : -1 < r₀) :
    HasDerivAt (fun r : ℝ ↦ ∫ t in Ici (1 : ℝ), gN n r t)
      (∫ t in Ici (1 : ℝ), gN (n + 1) r₀ t) r₀ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := g_norm_bound_uniform
  let bound : ℝ → ℝ := fun t ↦ (π ^ (n + 1)) * (t ^ (n + 1) * rexp (-(π * (r₀ + 1)) * t)) * C₀
  have h_bound : ∀ᵐ t ∂μIciOne, ∀ r ∈ Metric.ball r₀ (1 : ℝ), ‖gN (n + 1) r t‖ ≤ bound t := by
    refine (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun t ht r hr ↦ ?_
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hr_lower : r₀ - 1 ≤ r := by
      nlinarith [abs_lt.1 (by simpa [Metric.mem_ball, dist_eq_norm] using hr : |r - r₀| < 1) |>.1]
    calc ‖gN (n + 1) r t‖
          = ‖MagicFunction.a.IntegralEstimates.I₆.coeff t‖ ^ (n + 1) * ‖g r t‖ := by simp [gN]
      _ ≤ (π * t) ^ (n + 1) * (C₀ * rexp (-2 * π * t) * rexp (-π * (r₀ - 1) * t)) :=
        mul_le_mul (by simpa using (coeff_norm_pow_of_nonneg (n := n + 1) (t := t) ht0).le)
          (le_mul_of_le_mul_of_nonneg_left (hC₀ r t ht) (Real.exp_le_exp.2 <| by
            simpa [mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg] using
              mul_le_mul_of_nonpos_left
                (mul_le_mul_of_nonneg_right hr_lower ht0 : (r₀ - 1) * t ≤ r * t)
                (by nlinarith [Real.pi_pos] : (-π : ℝ) ≤ 0)) (by positivity))
          (by positivity) (pow_nonneg (mul_nonneg Real.pi_pos.le ht0) (n + 1))
      _ = bound t := by
        simp only [bound, mul_pow, ← show rexp (-2 * π * t) * rexp (-π * (r₀ - 1) * t) =
          rexp (-(π * (r₀ + 1)) * t) by rw [← Real.exp_add]; ring_nf]; ring
  have bound_integrable : Integrable bound μIciOne := by
    simpa [bound, mul_assoc, mul_left_comm, mul_comm] using
      (show Integrable (fun t : ℝ ↦ t ^ (n + 1) * rexp (-(π * (r₀ + 1)) * t)) μIciOne by
        simpa [IntegrableOn, μIciOne] using
          MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := n + 1)
            (b := π * (r₀ + 1)) (mul_pos Real.pi_pos (by linarith))).const_mul ((π ^ (n + 1)) * C₀)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μIciOne)
    (F := fun r t ↦ gN n r t) (x₀ := r₀) (s := Metric.ball r₀ (1 : ℝ))
    (hs := by simpa using Metric.ball_mem_nhds r₀ (by norm_num))
    (hF_meas := .of_forall fun r ↦ aestronglyMeasurable_gN (n := n) (r := r))
    (hF_int := integrable_gN (n := n) (r := r₀) (by linarith))
    (hF'_meas := aestronglyMeasurable_gN (n := n + 1) (r := r₀))
    (h_bound := h_bound) (bound_integrable := bound_integrable)
    (h_diff := ae_of_all _ fun t r _ ↦ by
      simpa [gN, show ∀ y : ℝ, g y t = (I * φ₂₄'' (I * t)) *
          cexp ((y : ℂ) * MagicFunction.a.IntegralEstimates.I₆.coeff t) by
        intro y; simp [g, MagicFunction.a.IntegralEstimates.I₆.coeff, mul_left_comm, mul_comm],
        pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        MathlibExt.RadialSchwartz.hasDerivAt_pow_mul_mul_cexp_ofReal_mul_const
          (a := I * φ₂₄'' (I * t)) (c := MagicFunction.a.IntegralEstimates.I₆.coeff t) (n := n)
          (x := r))).2

/-- The `n`-th iterated derivative of `I₂₄₆'` is `2 * ∫ t in Ici 1, gN n r t` for `r > -1`. -/
private lemma iteratedDeriv_I₂₄₆'_eq_integral_gN :
    ∀ n : ℕ, ∀ r : ℝ, -1 < r → iteratedDeriv n I₂₄₆' r = 2 * ∫ t in Ici (1 : ℝ), gN n r t := by
  intro n
  induction n with
  | zero => intro r _; simp [gN, I₂₄₆'_eq_integral_g]
  | succ n hn =>
    intro r hr
    calc iteratedDeriv (n + 1) I₂₄₆' r
        = deriv (iteratedDeriv n I₂₄₆') r := congrFun iteratedDeriv_succ r
      _ = deriv (fun x : ℝ ↦ 2 * ∫ t in Ici (1 : ℝ), gN n x t) r :=
        Filter.EventuallyEq.deriv_eq
          (by filter_upwards [Ioi_mem_nhds hr] with x hx using hn x hx)
      _ = 2 * ∫ t in Ici (1 : ℝ), gN (n + 1) r t :=
        ((hasDerivAt_integral_gN (n := n) (r₀ := r) hr).const_mul (2 : ℂ)).deriv

/-- Pointwise bound `‖gN n r t‖ ≤ B t * rexp (-π r)` for `t ≥ 1`, `r ≥ 0`,
where `B t = C₀ * π^n * t^n * rexp(-2π t)`. -/
private lemma gN_norm_le_B_mul_exp {n : ℕ} {C₀ : ℝ} (hC₀_pos : 0 < C₀) {r t : ℝ}
    (hC₀ : ∀ r : ℝ, ∀ t ∈ Ici (1 : ℝ),
      ‖g r t‖ ≤ C₀ * rexp (-2 * π * t) * rexp (-π * r * t))
    (hr : 0 ≤ r) (ht : t ∈ Ici (1 : ℝ)) :
    ‖gN n r t‖ ≤ (C₀ * (π ^ n) * (t ^ n * rexp (-(2 * π) * t))) * rexp (-π * r) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  calc ‖gN n r t‖ = ‖MagicFunction.a.IntegralEstimates.I₆.coeff t‖ ^ n * ‖g r t‖ := by
        simp [gN]
    _ ≤ ((π ^ n) * (t ^ n)) * (C₀ * rexp (-2 * π * t) * rexp (-π * r)) :=
      mul_le_mul (by simpa [mul_pow] using (coeff_norm_pow_of_nonneg (n := n) (t := t) ht0).le)
        (le_mul_of_le_mul_of_nonneg_left (hC₀ r t ht) (Real.exp_le_exp.2 <| by
          nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (ht : (1 : ℝ) ≤ t) hr])
          (by positivity)) (by positivity) (by positivity)
    _ = (C₀ * (π ^ n) * (t ^ n * rexp (-(2 * π) * t))) * rexp (-π * r) := by
      simp [mul_assoc, mul_left_comm, mul_comm]

lemma iteratedDeriv_bound (n : ℕ) :
    ∃ C₁ > 0, ∀ r : ℝ, 0 ≤ r → ‖iteratedDeriv n I₂₄₆' r‖ ≤ C₁ * rexp (-π * r) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := g_norm_bound_uniform
  let B : ℝ → ℝ := fun t ↦ C₀ * (π ^ n) * (t ^ n * rexp (-(2 * π) * t))
  have hB_int : IntegrableOn B (Ici (1 : ℝ)) volume := integrableOn_B_const n C₀
  let A : ℝ := ∫ t in Ici (1 : ℝ), B t
  have hA_nonneg : 0 ≤ A := MeasureTheory.setIntegral_nonneg measurableSet_Ici
    fun t ht ↦ by have : 0 ≤ t := zero_le_one.trans ht; simp only [B]; positivity
  refine ⟨2 * (A + 1), by nlinarith [hA_nonneg], fun r hr ↦ ?_⟩
  have hr' : (-1 : ℝ) < r := lt_of_lt_of_le (by norm_num) hr
  have hgN_le : ‖∫ t in Ici (1 : ℝ), gN n r t‖ ≤ ∫ t in Ici (1 : ℝ), B t * rexp (-π * r) :=
    (norm_integral_le_integral_norm (gN n r)).trans <| setIntegral_mono_on
      (by simpa [IntegrableOn, μIciOne] using (integrable_gN (n := n) (r := r) (by linarith)).norm)
      (by simpa [IntegrableOn, mul_assoc] using hB_int.mul_const (rexp (-π * r)))
      measurableSet_Ici fun t ht ↦ gN_norm_le_B_mul_exp (n := n) hC₀_pos hC₀ hr ht
  simpa [mul_assoc, mul_left_comm, mul_comm] using calc
    ‖iteratedDeriv n I₂₄₆' r‖ = 2 * ‖∫ t in Ici (1 : ℝ), gN n r t‖ := by
      rw [iteratedDeriv_I₂₄₆'_eq_integral_gN n r hr']; simp
    _ ≤ 2 * ∫ t in Ici (1 : ℝ), B t * rexp (-π * r) := by gcongr
    _ = 2 * (A * rexp (-π * r)) := by
      rw [MeasureTheory.integral_mul_const (μ := volume.restrict (Ici (1 : ℝ)))]
    _ ≤ (2 * (A + 1)) * rexp (-π * r) := by nlinarith [hA_nonneg, Real.exp_pos (-π * r)]

/-- Schwartz-type decay of the contour piece $I_6'$ (`I₂₄₆'`) on $[0, \infty)$: for all
$k, n \in \mathbb{N}$ there is $C$ with $x^k\,\lVert D^n I_6'(x)\rVert \le C$ for every real
$x \ge 0$, where $D^n$ is the $n$-th iterated (Fréchet) derivative. -/
public theorem decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂₄₆' x‖ ≤ C := fun k n ↦ by
  simpa using decay_of_bounding_uniform_norm_iteratedDeriv
    (I := I₂₄₆') (n := n) (iteratedDeriv_bound (n := n)) k

end a.IntegralEstimates.I₆

end MathlibExt.Geometry.SpherePacking.Dim24
