/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/MagicFunction/g/CohnElkies/AnotherIntegral/A/IntegralLemmas.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) 2025 Auguste Poiroux. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Auguste Poiroux, Chris Birkbeck

`SpherePacking/UpperBound.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/
module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.a.Eigenfunction
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.b.Eigenfunction
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.HardInequality
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Phi
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Psi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The 24-dimensional magic function and its Laplace kernels

We define the Cohn–Kumar–Miller–Radchenko–Viazovska function `f₂₄` on `ℝ²⁴` as a combination of
the Fourier eigenfunctions `a₂₄` (eigenvalue `1`) and `b₂₄` (eigenvalue `-1`), compute its Fourier
transform, and reduce its normalisation `f₂₄ 0 = 𝓕 f₂₄ 0 = 1` to the special value `a₂₄ 0`.

We also define the kernels `A₂₄`, `B₂₄` of the Laplace representations of `f₂₄` and `𝓕 f₂₄`
[CKMRV, §4, p. 11 and (4.3)] and the main growth term `m₂₄` of `B₂₄` [CKMRV, p. 13], express
`A₂₄`, `B₂₄` through the quasimodular forms `F₂₄`, `G₂₄` and `Δ` on the imaginary axis, and derive
their signs from the inequalities [CKMRV, (4.1), (4.4), Lemma A.3].

Our `A₂₄` and `B₂₄` are the kernels `A` and `B` of [CKMRV, §4] multiplied by `28304640 / π`.

## Main definitions

* `f₂₄`: the magic function `-(πi/113218560) a₂₄ - (i/(262080π)) b₂₄` [CKMRV, §4].
* `A₂₄`, `B₂₄`: the Laplace kernels `t¹⁰ φ(i/t) ∓ (432/π²) ψ_I(it)`.
* `m₂₄`: the main term `(725760/π) e^{2πt} (t - 10/(3π))` of `B₂₄` at infinity.

## Main statements

* `fourier_f₂₄`: `𝓕 f₂₄ = -(πi/113218560) a₂₄ + (i/(262080π)) b₂₄`.
* `f₂₄_zero_of`, `fourier_f₂₄_zero_of`: `f₂₄ 0 = 1` and `𝓕 f₂₄ 0 = 1` given
  `a₂₄ 0 = 113218560 i / π`.
* `A₂₄_eq_FG_div_Delta`, `B₂₄_eq_FG_div_Delta`: the kernels in terms of `F₂₄`, `G₂₄`, `Δ`.
* `A₂₄_neg`, `B₂₄_pos`, `m₂₄_lt_B₂₄`: the sign conditions of [CKMRV, §4].
* `integral_m₂₄_Ioi`: the Laplace transform of `m₂₄` on `(1, ∞)` [CKMRV, p. 13].

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 4.
-/

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped FourierTransform SchwartzMap Real
open Complex Filter Topology MeasureTheory

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

noncomputable section

/-! ### The magic function -/

/-- The magic function of [CKMRV, §4], the Schwartz function on $\mathbb{R}^{24}$

$$f_{24} = -\frac{\pi i}{113218560}\, a_{24} - \frac{i}{262080\,\pi}\, b_{24},$$

where $a_{24}$ (`a₂₄`) and $b_{24}$ (`b₂₄`) are the radial Fourier eigenfunctions of
eigenvalues $1$ and $-1$ of [CKMRV, (2.6), Lemma 3.1]. -/
@[expose] public def f₂₄ : 𝓢(ℝ²⁴, ℂ) :=
  (-((π : ℂ) * I) / 113218560) • a₂₄ + (-I / (262080 * (π : ℂ))) • b₂₄

/-- The Fourier transform of the magic function $f_{24}$ (`f₂₄`) [CKMRV, §4]:

$$\mathcal{F} f_{24} = -\frac{\pi i}{113218560}\, a_{24} + \frac{i}{262080\,\pi}\, b_{24}.$$
-/
public theorem fourier_f₂₄ :
    𝓕 f₂₄ = (-((π : ℂ) * I) / 113218560) • a₂₄ - (-I / (262080 * (π : ℂ))) • b₂₄ := by
  rw [show 𝓕 f₂₄ = FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) f₂₄ from by simp]
  simp only [f₂₄, map_add, map_smul, eig_a₂₄, eig_b₂₄, smul_neg, ← sub_eq_add_neg]

private lemma coeff_mul_a₂₄_zero :
    (-((π : ℂ) * I) / 113218560) * (113218560 * I / π) = 1 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (by norm_num) hπ)]
  linear_combination (-113218560 * (π : ℂ)) * I_sq

/-- Normalisation of the magic function at the origin: if $a_{24}(0) = 113218560\, i/\pi$
[CKMRV, §2], then $f_{24}(0) = 1$ [CKMRV, §4]. -/
public theorem f₂₄_zero_of (ha : a₂₄ 0 = 113218560 * I / π) : f₂₄ 0 = 1 := by
  simp only [f₂₄, add_apply, smul_apply, smul_eq_mul, ha, b₂₄_zero,
    mul_zero, add_zero]
  exact coeff_mul_a₂₄_zero

/-- Normalisation of the Fourier transform of the magic function at the origin: if
$a_{24}(0) = 113218560\, i/\pi$ [CKMRV, §2], then $(\mathcal{F} f_{24})(0) = 1$ [CKMRV, §4]. -/
public theorem fourier_f₂₄_zero_of (ha : a₂₄ 0 = 113218560 * I / π) : 𝓕 f₂₄ 0 = 1 := by
  rw [fourier_f₂₄]
  simp only [sub_apply, smul_apply, smul_eq_mul, ha, b₂₄_zero,
    mul_zero, sub_zero]
  exact coeff_mul_a₂₄_zero

/-! ### The Laplace kernels -/

/-- The kernel of the Laplace representation of $f_{24}$: for real $t$,

$$A_{24}(t) = t^{10} \operatorname{Re} \varphi(i/t)
- \frac{432}{\pi^2} \operatorname{Re} \psi_I(it),$$

where $\varphi$ (`φ₂₄`) and $\psi_I$ (`ψI₂₄`) are the forms of [CKMRV, (2.1), (3.1)], each
extended by $0$ outside $\mathbb{H}$ (so $A_{24}(t) = 0$ for $t \le 0$). For $t > 0$ it is
$28304640/\pi$ times the kernel $A$ of [CKMRV, §4]. -/
@[expose] public def A₂₄ (t : ℝ) : ℝ :=
  t ^ 10 * (φ₂₄'' (I / t)).re - 432 / π ^ 2 * (ψI₂₄' (I * t)).re

/-- The kernel of the Laplace representation of $\mathcal{F} f_{24}$: for real $t$,

$$B_{24}(t) = t^{10} \operatorname{Re} \varphi(i/t)
+ \frac{432}{\pi^2} \operatorname{Re} \psi_I(it),$$

where $\varphi$ (`φ₂₄`) and $\psi_I$ (`ψI₂₄`) are the forms of [CKMRV, (2.1), (3.1)], each
extended by $0$ outside $\mathbb{H}$ (so $B_{24}(t) = 0$ for $t \le 0$). For $t > 0$ it is
$28304640/\pi$ times the kernel $B$ of [CKMRV, (4.3)]. -/
@[expose] public def B₂₄ (t : ℝ) : ℝ :=
  t ^ 10 * (φ₂₄'' (I / t)).re + 432 / π ^ 2 * (ψI₂₄' (I * t)).re

/-- The main term of $B_{24}$ at infinity: for real $t$,
$m_{24}(t) = \frac{725760}{\pi} e^{2\pi t} \left(t - \frac{10}{3\pi}\right)$. It is
$28304640/\pi$ times $\frac{1}{39} t e^{2\pi t} - \frac{10}{117\pi} e^{2\pi t}$ of
[CKMRV, p. 13]. -/
@[expose] public def m₂₄ (t : ℝ) : ℝ :=
  725760 / π * Real.exp (2 * π * t) * (t - 10 / (3 * π))

private lemma I_div_eq {t : ℝ} (ht : 0 < t) :
    (I / t : ℂ) = (axisPt (1 / t) (one_div_pos.2 ht) : ℂ) := by
  change (I / t : ℂ) = I * ((1 / t : ℝ) : ℂ)
  push_cast
  ring

/-- `φ(i/t) = -F₂₄(i/t) / Δ(i/t)²` on the imaginary axis. -/
private lemma re_φ₂₄''_I_div {t : ℝ} (ht : 0 < t) :
    (φ₂₄'' (I / t)).re = -F₂₄Real (1 / t) / ΔReal (1 / t) ^ 2 := by
  have hs : 0 < 1 / t := one_div_pos.2 ht
  simp only [F₂₄Real, ΔReal]
  rw [I_div_eq ht, φ₂₄''_coe, φ₂₄_eq_neg_F₂₄_div, F₂₄_imag_axis_real.apply_axisPt hs,
    Delta_imag_axis_pos.1.apply_axisPt hs, ← ofReal_pow, ← ofReal_neg, ← ofReal_div, ofReal_re]

/-- `ψ_I(it) = -t¹⁰ ψ_S(i/t) = t¹⁰ G₂₄(i/t) / Δ(i/t)²` on the imaginary axis. -/
private lemma re_ψI₂₄'_I_mul {t : ℝ} (ht : 0 < t) :
    (ψI₂₄' (I * t)).re = t ^ 10 * G₂₄Real (1 / t) / ΔReal (1 / t) ^ 2 := by
  have hs : 0 < 1 / t := one_div_pos.2 ht
  rw [ψI₂₄'_I_mul ht, I_div_eq ht, ψS₂₄'_coe, ψS₂₄_eq_neg_G₂₄_div,
    G₂₄_imag_axis_real.apply_axisPt hs, Delta_imag_axis_pos.1.apply_axisPt hs]
  rw [show -(t : ℂ) ^ 10 * (-((G₂₄.resToImagAxis (1 / t)).re : ℂ) /
      ((Δ.resToImagAxis (1 / t)).re : ℂ) ^ 2) =
      ((t ^ 10 * G₂₄Real (1 / t) / ΔReal (1 / t) ^ 2 : ℝ) : ℂ) by
    simp only [G₂₄Real, ΔReal]; push_cast; ring, ofReal_re]

/-- [CKMRV, §4] For $t > 0$,

$$A_{24}(t) = \frac{t^{10} \left(-F_{24}(i/t) - \frac{432}{\pi^2} G_{24}(i/t)\right)}
{\Delta(i/t)^2},$$

where $F_{24} = -\Delta^2 \varphi$ (`F₂₄`) and $G_{24} = -\Delta^2 \psi_S$ (`G₂₄`), and
$F_{24}$, $G_{24}$, $\Delta$ stand for the real parts of their values on the imaginary axis. -/
public theorem A₂₄_eq_FG_div_Delta {t : ℝ} (ht : 0 < t) :
    A₂₄ t = t ^ 10 * (-(F₂₄Real (1 / t)) - 432 * π ^ (-2 : ℤ) * G₂₄Real (1 / t)) /
      ΔReal (1 / t) ^ 2 := by
  rw [A₂₄, re_φ₂₄''_I_div ht, re_ψI₂₄'_I_mul ht, zpow_neg, zpow_two]
  ring

/-- [CKMRV, §4] For $t > 0$,

$$B_{24}(t) = \frac{t^{10} \left(-F_{24}(i/t) + \frac{432}{\pi^2} G_{24}(i/t)\right)}
{\Delta(i/t)^2},$$

where $F_{24} = -\Delta^2 \varphi$ (`F₂₄`) and $G_{24} = -\Delta^2 \psi_S$ (`G₂₄`), and
$F_{24}$, $G_{24}$, $\Delta$ stand for the real parts of their values on the imaginary axis. -/
public theorem B₂₄_eq_FG_div_Delta {t : ℝ} (ht : 0 < t) :
    B₂₄ t = t ^ 10 * (-(F₂₄Real (1 / t)) + 432 * π ^ (-2 : ℤ) * G₂₄Real (1 / t)) /
      ΔReal (1 / t) ^ 2 := by
  rw [B₂₄, re_φ₂₄''_I_div ht, re_ψI₂₄'_I_mul ht, zpow_neg, zpow_two]
  ring

private lemma ΔReal_pos {s : ℝ} (hs : 0 < s) : 0 < ΔReal s := Delta_imag_axis_pos.2 s hs

/-- [CKMRV, (4.1)] The kernel $A_{24}$ (`A₂₄`) is negative: $A_{24}(t) < 0$ for every $t > 0$. -/
public theorem A₂₄_neg {t : ℝ} (ht : 0 < t) : A₂₄ t < 0 := by
  have hs : 0 < 1 / t := one_div_pos.2 ht
  rw [A₂₄_eq_FG_div_Delta ht]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos ht 10)
    (by linarith [FG₂₄_inequality_1 hs])) (pow_pos (ΔReal_pos hs) 2)

/-- [CKMRV, (4.4)] The kernel $B_{24}$ (`B₂₄`) is positive: $B_{24}(t) > 0$ for every $t > 0$. -/
public theorem B₂₄_pos {t : ℝ} (ht : 0 < t) : 0 < B₂₄ t := by
  have hs : 0 < 1 / t := one_div_pos.2 ht
  rw [B₂₄_eq_FG_div_Delta ht]
  exact div_pos (mul_pos (pow_pos ht 10) (by linarith [FG₂₄_inequality_2 hs]))
    (pow_pos (ΔReal_pos hs) 2)

/-- [CKMRV, (4.5), Lemma A.3] For $t \ge 1$, $m_{24}(t) < B_{24}(t)$, that is
$B(t) > \frac{1}{39} t e^{2\pi t} - \frac{10}{117\pi} e^{2\pi t}$ in the normalisation of
[CKMRV, §4]. -/
public theorem m₂₄_lt_B₂₄ {t : ℝ} (ht : 1 ≤ t) : m₂₄ t < B₂₄ t := by
  rw [B₂₄_eq_FG_div_Delta (by linarith)]
  exact B₂₄_gt_main ht

/-! ### The Laplace transform of the main term -/

private lemma tendsto_affine_mul_exp {c : ℝ} (hc : 0 < c) (α β : ℝ) :
    Tendsto (fun t : ℝ => -((α * t + β) / c + α / c ^ 2) * Real.exp (-(c * t))) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t * Real.exp (-(c * t))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    simp only [Function.comp_apply, id_eq, pow_one]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have h2 : Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
  have h := (h1.const_mul (-(α / c))).add (h2.const_mul (-(β / c + α / c ^ 2)))
  rw [mul_zero, mul_zero, add_zero] at h
  exact h.congr fun t => by ring

private lemma hasDerivAt_affine_mul_exp {c : ℝ} (hc : c ≠ 0) (α β t : ℝ) :
    HasDerivAt (fun t : ℝ => -((α * t + β) / c + α / c ^ 2) * Real.exp (-(c * t)))
      ((α * t + β) * Real.exp (-(c * t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => -((α * t + β) / c + α / c ^ 2)) (-(α * 1 / c)) t :=
    ((((hasDerivAt_id' t).const_mul α).add_const β).div_const c).add_const (α / c ^ 2) |>.neg
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(c * t))) (Real.exp (-(c * t)) * -(c * 1)) t :=
    ((hasDerivAt_id' t).const_mul c).neg.exp
  exact (h1.mul h2).congr_deriv (by field_simp; ring)

/-- [CKMRV, p. 13] For $u > 2$, the Laplace transform of $m_{24}$ (`m₂₄`) on $(1, \infty)$ is

$$\int_1^\infty m_{24}(t)\, e^{-\pi u t}\, dt
= \frac{241920\,\big((10 - 3\pi)(2 - u) + 3\big)}{\pi^3 (u - 2)^2}\, e^{-\pi (u - 2)},$$

that is $28304640/\pi$ times
$\frac{(10 - 3\pi)(2 - u) + 3}{117 \pi^2 (u - 2)^2}\, e^{-\pi(u-2)}$. -/
public theorem integral_m₂₄_Ioi {u : ℝ} (hu : 2 < u) :
    ∫ t in Set.Ioi (1 : ℝ), m₂₄ t * Real.exp (-π * u * t) =
      241920 * ((10 - 3 * π) * (2 - u) + 3) / (π ^ 3 * (u - 2) ^ 2) *
        Real.exp (-π * (u - 2)) := by
  have hπ := Real.pi_pos
  have hu2 : u - 2 ≠ 0 := (sub_pos.2 hu).ne'
  have hc : 0 < π * (u - 2) := mul_pos hπ (sub_pos.2 hu)
  set α : ℝ := 725760 / π with hα
  set β : ℝ := -(725760 / π * (10 / (3 * π))) with hβ
  have hint : ∀ t : ℝ, m₂₄ t * Real.exp (-π * u * t) =
      (α * t + β) * Real.exp (-(π * (u - 2) * t)) := fun t => by
    rw [hα, hβ, m₂₄, show -(π * (u - 2) * t) = 2 * π * t + -π * u * t by ring, Real.exp_add]
    ring
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-(π * (u - 2) * t))) (Set.Ioi 1) := by
    simpa using integrableOn_exp_mul_Ioi (a := -(π * (u - 2))) (by linarith) 1
  have hlin : IntegrableOn (fun t : ℝ => (1 * t + 0) * Real.exp (-(π * (u - 2) * t)))
      (Set.Ioi 1) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hasDerivAt_affine_mul_exp hc.ne' 1 0 t)
      (fun t ht => mul_nonneg (by linarith [(Set.mem_Ioi.1 ht)]) (Real.exp_pos _).le)
      (tendsto_affine_mul_exp hc 1 0)
  have hInt : IntegrableOn (fun t : ℝ => (α * t + β) * Real.exp (-(π * (u - 2) * t)))
      (Set.Ioi 1) :=
    IntegrableOn.congr_fun ((hlin.const_mul α).add (hexp.const_mul β))
      (fun t _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  refine (setIntegral_congr_fun measurableSet_Ioi (fun t _ => hint t)).trans
    ((integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ => hasDerivAt_affine_mul_exp hc.ne' α β t) hInt
      (tendsto_affine_mul_exp hc α β)).trans ?_)
  rw [show -(π * (u - 2) * 1) = -π * (u - 2) by ring, hα, hβ]
  field_simp
  ring

end

end MathlibExt.Geometry.SpherePacking.Dim24
