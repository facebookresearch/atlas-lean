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

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.AnalyticContinuation
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.a.Basic
import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Helpers

/-!
# The Laplace integrand of `a₂₄'` and its integrability

Cohn, Kumar, Miller, Radchenko and Viazovska show that for `u > 4` the radial profile of the `+1`
eigenfunction is a Laplace transform [CKMRV, (2.7)]:
`a(u) = 4i sin²(πu/2) ∫₀^∞ t¹⁰ φ(i/t) e^{-πut} dt`.
This file collects the ingredients: the integrand and its integrability for `u > 4`, the
values of the contour integrands on the imaginary axis, the second difference identity
`φ(-1/(z+1))(z+1)¹⁰ - 2φ(-1/z)z¹⁰ + φ(-1/(z-1))(z-1)¹⁰ = 2φ(z)` [CKMRV, p. 5], the growth bound
`‖φ(-1/w) w¹⁰‖ = O(t² e^{4πt})` on the strip `|re w| ≤ 1`, `im w = t ≥ 1`, and the integrability
of the contour integrands along vertical rays.

## Main statements

* `integrableOn_Ioi_mul_exp_of_bounds`: integrability of `f(t) e^{-πut}` on `(0, ∞)` from a bound
  on `(0, 1]` and an exponential bound on `[1, ∞)`.
* `aLaplaceIntegrand₂₄_integrableOn`: integrability of `t¹⁰ φ(i/t) e^{-πut}` for `u > 4`.
* `φ₂₄''_neg_inv_mul_pow_ten`: `φ(-1/w) w¹⁰ = w² φ(w) + w φ₁(w) + φ₂(w)` [CKMRV, (2.2)].
* `Φ_finite_difference_imag_axis₂₄`: the second difference identity on the imaginary axis.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped UpperHalfPlane Topology Interval
open Complex Real MeasureTheory Filter Set
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.SlashGenerators a.ComplexIntegrands

noncomputable section

/-! ### Exponential factors -/

/-- For real $c$, $u$ and $t$, $e^{c\pi t}\, e^{-\pi u t} = e^{-\pi (u - c) t}$. -/
public lemma exp_mul_exp_neg_pi_mul (c u t : ℝ) :
    Real.exp (c * π * t) * Real.exp (-π * u * t) = Real.exp (-(π * (u - c)) * t) := by
  rw [← Real.exp_add]; congr 1; ring

/-- For real $u$ and complex $z$, $\lvert e^{\pi i u z}\rvert = e^{-\pi u \operatorname{Im} z}$. -/
public lemma norm_cexp_pi_I_ofReal_mul (u : ℝ) (z : ℂ) :
    ‖cexp ((π : ℂ) * I * (u : ℂ) * z)‖ = Real.exp (-π * u * z.im) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

/-- On the imaginary axis: for real $u$ and $t$, $e^{\pi i u (t i)} = e^{-\pi u t}$. -/
public lemma cexp_pi_I_mul_I_mul (u t : ℝ) :
    cexp ((π : ℂ) * I * (u : ℂ) * ((t : ℂ) * I)) = (Real.exp (-π * u * t) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1; push_cast; linear_combination (π : ℂ) * u * t * I_sq

/-- **Integrability of a Laplace integrand.** Let $f : \mathbb{R} \to \mathbb{C}$ be continuous on
$(0, \infty)$ with $\lvert f(t)\rvert \le M$ for $t \in (0, 1]$ and
$\lvert f(t)\rvert \le C e^{ct}$ for $t \ge 1$, and let $u \ge 0$ with $c < \pi u$. Then
$t \mapsto f(t)\, e^{-\pi u t}$ is integrable on $(0, \infty)$. -/
public lemma integrableOn_Ioi_mul_exp_of_bounds {f : ℝ → ℂ} {u M C c : ℝ}
    (hcont : ContinuousOn f (Ioi 0)) (hsmall : ∀ t ∈ Ioc (0 : ℝ) 1, ‖f t‖ ≤ M)
    (hlarge : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (c * t)) (hu : 0 ≤ u) (hcu : c < π * u) :
    IntegrableOn (fun t : ℝ => f t * (Real.exp (-π * u * t) : ℂ)) (Ioi 0) := by
  have hcont' : ContinuousOn (fun t : ℝ => f t * (Real.exp (-π * u * t) : ℂ)) (Ioi 0) :=
    hcont.mul (by fun_prop)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((hcont'.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) M ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h0 : 0 ≤ π * u * t := mul_nonneg (mul_nonneg Real.pi_pos.le hu) ht.1.le
    have hexp : Real.exp (-π * u * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc ‖f t‖ * Real.exp (-π * u * t) ≤ M * 1 :=
          mul_le_mul (hsmall t ht) hexp (Real.exp_pos _).le ((norm_nonneg _).trans (hsmall t ht))
      _ = M := mul_one M
  · have hb : 0 < π * u - c := by linarith
    refine Integrable.mono' (μ := volume.restrict (Ioi 1))
      ((exp_neg_integrableOn_Ioi 1 hb).const_mul C)
      ((hcont'.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖f t‖ * Real.exp (-π * u * t) ≤ (C * Real.exp (c * t)) * Real.exp (-π * u * t) :=
          mul_le_mul_of_nonneg_right (hlarge t (le_of_lt ht)) (Real.exp_pos _).le
      _ = C * Real.exp (-(π * u - c) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ### The Laplace integrand -/

/-- The Laplace integrand of [CKMRV, (2.7)]: for real $u$ and $t$, the value
$t^{10} \varphi(i/t)\, e^{-\pi u t}$, where $\varphi$ (`φ₂₄''`) is the kernel of [CKMRV, (2.1)]
extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def aLaplaceIntegrand₂₄ (u t : ℝ) : ℂ :=
  ((t : ℂ) ^ 10 * φ₂₄'' (I / t)) * (Real.exp (-π * u * t) : ℂ)

/-- `im (i / t) = t⁻¹`. -/
private lemma im_I_div_ofReal (t : ℝ) : (I / (t : ℂ)).im = t⁻¹ := by
  simp [Complex.div_im, Complex.normSq]

/-- The function $t \mapsto \varphi(i/t)$ is continuous on $(0, \infty)$, where $\varphi$
(`φ₂₄''`) is extended by $0$ outside $\mathbb{H}$. -/
public lemma continuousOn_φ₂₄''_I_div : ContinuousOn (fun t : ℝ => φ₂₄'' (I / t)) (Ioi 0) :=
  φ₂₄''_holo.continuousOn.comp
    (continuousOn_const.div Complex.continuous_ofReal.continuousOn fun _ ht => mod_cast ht.ne')
    fun t ht => by
      change 0 < (I / (t : ℂ)).im
      rw [im_I_div_ofReal]; exact inv_pos.2 ht

/-- Let $C_0 \ge 0$ with $\lvert \varphi(z)\rvert \le C_0 e^{-2\pi \operatorname{Im} z}$ for every
$z \in \mathbb{C}$ with $\operatorname{Im} z > 1/2$, where $\varphi$ is `φ₂₄''`. Then
$\lvert \varphi(i/t)\rvert \le C_0$ for $0 < t \le 1$. -/
public lemma norm_φ₂₄''_I_div_le_of_le_one {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h : ∀ z : ℂ, 1 / 2 < z.im → ‖φ₂₄'' z‖ ≤ C₀ * Real.exp (-2 * π * z.im)) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) : ‖φ₂₄'' (I / t)‖ ≤ C₀ := by
  have h1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 ht1
  refine (h _ (by rw [im_I_div_ofReal]; linarith)).trans ?_
  refine mul_le_of_le_one_right hC₀ (Real.exp_le_one_iff.2 ?_)
  rw [im_I_div_ofReal]
  have := mul_pos Real.pi_pos (inv_pos.2 ht0)
  nlinarith

/-- The Laplace integral of [CKMRV, (2.7)] converges for $u > 4$: the function
$t \mapsto t^{10} \varphi(i/t)\, e^{-\pi u t}$ is integrable on $(0, \infty)$, where $\varphi$
(`φ₂₄''`) is extended by $0$ outside $\mathbb{H}$. -/
public lemma aLaplaceIntegrand₂₄_integrableOn {u : ℝ} (hu : 4 < u) :
    IntegrableOn (fun t : ℝ => ((t : ℂ) ^ 10 * φ₂₄'' (I / t)) * (Real.exp (-π * u * t) : ℂ))
      (Ioi 0) := by
  obtain ⟨C₀, hC₀, hC₀b⟩ := exists_pos_norm_φ₂₄''_le
  obtain ⟨C, hC⟩ := exists_bound_t10_phi_I_div
  refine integrableOn_Ioi_mul_exp_of_bounds (f := fun t : ℝ => (t : ℂ) ^ 10 * φ₂₄'' (I / t))
    (M := C₀) (C := C) (c := 4 * π) ?_ ?_ (fun t ht => hC t ht) (by linarith)
    (by nlinarith [Real.pi_pos])
  · exact (Complex.continuous_ofReal.continuousOn.pow 10).mul continuousOn_φ₂₄''_I_div
  · intro t ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    calc t ^ 10 * ‖φ₂₄'' (I / t)‖ ≤ 1 * C₀ :=
          mul_le_mul (pow_le_one₀ ht.1.le ht.2)
            (norm_φ₂₄''_I_div_le_of_le_one hC₀.le hC₀b ht.1 ht.2) (norm_nonneg _) zero_le_one
      _ = C₀ := one_mul _

/-! ### The contour integrands on the imaginary axis -/

/-- For real $u$ and $t$, the contour integrands `Φ₁' u` and `Φ₅' u` satisfy
$\Phi_1'(u)(-1 + t i) = e^{-\pi i u}\, \Phi_5'(u)(t i)$. -/
public lemma Φ₁'_shift_left₂₄ (u t : ℝ) :
    Φ₁' u ((-1 : ℂ) + (t : ℂ) * I) = cexp (-(((π * u : ℝ) : ℂ) * I)) * Φ₅' u ((t : ℂ) * I) := by
  simp [Φ₁', Φ₅', mul_add, div_eq_mul_inv, Complex.exp_add, mul_assoc, mul_left_comm, mul_comm]

/-- For real $u$ and $t$, the contour integrands `Φ₃' u` and `Φ₅' u` satisfy
$\Phi_3'(u)(1 + t i) = e^{\pi i u}\, \Phi_5'(u)(t i)$. -/
public lemma Φ₃'_shift_right₂₄ (u t : ℝ) :
    Φ₃' u ((1 : ℂ) + (t : ℂ) * I) = cexp (((π * u : ℝ) : ℂ) * I) * Φ₅' u ((t : ℂ) * I) := by
  simp [Φ₃', Φ₅', mul_add, add_assoc, mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg,
    div_eq_mul_inv, Complex.exp_add]

/-- On the imaginary axis: for real $u$ and $t$,
$\Phi_5'(u)(t i) = -t^{10} \varphi(i/t)\, e^{-\pi u t}$, the negative of `aLaplaceIntegrand₂₄ u t`,
where $\Phi_5'(u)(z) = \varphi(-1/z)\, z^{10} e^{\pi i u z}$ is `Φ₅' u` and $\varphi$ (`φ₂₄''`) is
extended by $0$ outside $\mathbb{H}$. -/
public lemma Φ₅'_imag_axis₂₄ (u t : ℝ) :
    Φ₅' u ((t : ℂ) * I) = -aLaplaceIntegrand₂₄ u t := by
  have harg : (-1 : ℂ) / ((t : ℂ) * I) = I / (t : ℂ) := by simp [div_eq_mul_inv]
  have hpow : ((t : ℂ) * I) ^ 10 = -(t : ℂ) ^ 10 := by rw [mul_pow, I_pow_ten]; ring
  simp only [Φ₅', aLaplaceIntegrand₂₄]
  rw [harg, hpow, cexp_pi_I_mul_I_mul]
  ring

/-! ### The quasimodularity relation in the form `φ(-1/w) w¹⁰` -/

/-- The quasimodularity relation [CKMRV, (2.2)] in the form: for $w \in \mathbb{C}$ with
$\operatorname{Im} w > 0$,
$\varphi(-1/w)\, w^{10} = w^2 \varphi(w) + w\, \varphi_1(w) + \varphi_2(w)$, where $\varphi$,
$\varphi_1$, $\varphi_2$ are `φ₂₄''`, `φ₂₄₁''`, `φ₂₄₂''`. -/
public lemma φ₂₄''_neg_inv_mul_pow_ten {w : ℂ} (hw : 0 < w.im) :
    φ₂₄'' (-1 / w) * w ^ 10 = w ^ 2 * φ₂₄'' w + w * φ₂₄₁'' w + φ₂₄₂'' w := by
  let wH : ℍ := ⟨w, hw⟩
  have h1 : φ₂₄'' (-1 / w) = φ₂₄ (ModularGroup.S • wH) := by rw [← φ₂₄''_coe, coe_S_smul]
  rw [h1]
  change φ₂₄ (ModularGroup.S • wH) * (wH : ℂ) ^ 10 =
    (wH : ℂ) ^ 2 * φ₂₄'' (wH : ℂ) + (wH : ℂ) * φ₂₄₁'' (wH : ℂ) + φ₂₄₂'' (wH : ℂ)
  rw [φ₂₄''_coe, φ₂₄₁''_coe, φ₂₄₂''_coe]
  have h := φ₂₄_S_transform wH
  have hz : (wH : ℂ) ≠ 0 := UpperHalfPlane.ne_zero wH
  calc φ₂₄ (ModularGroup.S • wH) * (wH : ℂ) ^ 10
        = (wH : ℂ) ^ 2 * ((wH : ℂ) ^ 8 * φ₂₄ (ModularGroup.S • wH)) := by ring
    _ = (wH : ℂ) ^ 2 * (φ₂₄ wH + φ₂₄₁ wH / wH + φ₂₄₂ wH / (wH : ℂ) ^ 2) := by rw [h]
    _ = _ := by field_simp

/-- A `1`-periodic function on `ℍ`, extended by `0`, is `1`-periodic on `{im z > 0}`. -/
private lemma ext_add_one {F : ℍ → ℂ} (hF : ∀ z : ℍ, F ((1 : ℝ) +ᵥ z) = F z) (z : ℂ)
    (hz : 0 < z.im) :
    (if h : 0 < (z + 1).im then F ⟨z + 1, h⟩ else 0) = (if h : 0 < z.im then F ⟨z, h⟩ else 0) := by
  have h1 : 0 < (z + 1).im := by simpa using hz
  have hv : (⟨z + 1, h1⟩ : ℍ) = (1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) := by ext; simp [add_comm]
  simp only [h1, hz, dite_true]
  rw [hv, hF]

/-- `φ₂₄₁''` is `1`-periodic on the upper half-plane. -/
private lemma φ₂₄₁''_add_one (z : ℂ) (hz : 0 < z.im) : φ₂₄₁'' (z + 1) = φ₂₄₁'' z :=
  ext_add_one φ₂₄₁_periodic z hz

/-- `φ₂₄₂''` is `1`-periodic on the upper half-plane. -/
private lemma φ₂₄₂''_add_one (z : ℂ) (hz : 0 < z.im) : φ₂₄₂'' (z + 1) = φ₂₄₂'' z :=
  ext_add_one φ₂₄₂_periodic z hz

/-- The second difference identity of [CKMRV, p. 5]: for `im w > 0`,
`φ(-1/(w+1))(w+1)¹⁰ - 2φ(-1/w)w¹⁰ + φ(-1/(w-1))(w-1)¹⁰ = 2φ(w)`. -/
private lemma φ₂₄''_second_difference {w : ℂ} (hw : 0 < w.im) :
    φ₂₄'' (-1 / (w + 1)) * (w + 1) ^ 10 - 2 * (φ₂₄'' (-1 / w) * w ^ 10) +
      φ₂₄'' (-1 / (w - 1)) * (w - 1) ^ 10 = 2 * φ₂₄'' w := by
  have hp : 0 < (w + 1).im := by simpa using hw
  have hm : 0 < (w - 1).im := by simpa using hw
  have hm1 : w - 1 + 1 = w := by ring
  rw [φ₂₄''_neg_inv_mul_pow_ten hp, φ₂₄''_neg_inv_mul_pow_ten hw, φ₂₄''_neg_inv_mul_pow_ten hm,
    φ₂₄''_add_one w hw, φ₂₄₁''_add_one w hw, φ₂₄₂''_add_one w hw,
    ← φ₂₄''_add_one (w - 1) hm, ← φ₂₄₁''_add_one (w - 1) hm, ← φ₂₄₂''_add_one (w - 1) hm, hm1]
  ring

/-- The second difference identity of [CKMRV, p. 5] on the imaginary axis: for real $u$ and
$t > 0$, the contour integrands `Φ₂' u`, `Φ₄' u`, `Φ₅' u`, `Φ₆' u` satisfy
$\Phi_2'(u)(ti) - 2\, \Phi_5'(u)(ti) + \Phi_4'(u)(ti) = 2\, \Phi_6'(u)(ti)$. -/
public lemma Φ_finite_difference_imag_axis₂₄ {u t : ℝ} (ht : 0 < t) :
    Φ₂' u ((t : ℂ) * I) - 2 * Φ₅' u ((t : ℂ) * I) + Φ₄' u ((t : ℂ) * I) =
      2 * Φ₆' u ((t : ℂ) * I) := by
  have hw : 0 < ((t : ℂ) * I).im := by simpa using ht
  have key := φ₂₄''_second_difference hw
  simp only [Φ₂', Φ₁', Φ₄', Φ₃', Φ₅', Φ₆']
  linear_combination cexp ((π : ℂ) * I * (u : ℂ) * ((t : ℂ) * I)) * key

/-! ### Growth on the strip and integrability along vertical rays -/

/-- [CKMRV, (2.1)-(2.4)] There is $K \ge 0$ such that
$\lvert \varphi(-1/w)\, w^{10}\rvert \le K\, t^2 e^{4\pi t}$ for every $w \in \mathbb{C}$ with
$t = \operatorname{Im} w \ge 1$ and $\lvert \operatorname{Re} w\rvert \le 1$, where $\varphi$ is
`φ₂₄''`. -/
public lemma exists_bound_norm_φ₂₄''_neg_inv_mul_pow_ten :
    ∃ K, 0 ≤ K ∧ ∀ w : ℂ, 1 ≤ w.im → |w.re| ≤ 1 →
      ‖φ₂₄'' (-1 / w) * w ^ 10‖ ≤ K * (w.im ^ 2 * Real.exp (4 * π * w.im)) := by
  obtain ⟨C₀, hC₀⟩ := norm_φ₂₄''_le
  obtain ⟨C₁, hC₁⟩ := norm_φ₂₄₁''_le
  obtain ⟨C₂, hC₂⟩ := norm_φ₂₄₂''_le
  set A := max C₀ 0
  set B := max C₁ 0
  set D := max C₂ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have hD : 0 ≤ D := le_max_right _ _
  refine ⟨4 * A + 2 * B + D, by positivity, fun w hw hre => ?_⟩
  set t := w.im with ht_def
  have ht0 : 0 < t := by linarith
  have hhalf : 1 / 2 < w.im := by linarith
  have hw_norm : ‖w‖ ≤ 2 * t := by
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ 1 + t := by rw [← ht_def, abs_of_pos ht0]; linarith
      _ ≤ 2 * t := by linarith
  have hφ : ‖φ₂₄'' w‖ ≤ A := by
    refine (hC₀ w hhalf).trans ?_
    calc C₀ * Real.exp (-2 * π * w.im) ≤ A * Real.exp (-2 * π * w.im) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])) hA
      _ = A := mul_one A
  have hφ₁ : ‖φ₂₄₁'' w‖ ≤ B * Real.exp (2 * π * t) :=
    (hC₁ w hhalf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hφ₂ : ‖φ₂₄₂'' w‖ ≤ D * Real.exp (4 * π * t) :=
    (hC₂ w hhalf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  set E := Real.exp (4 * π * t)
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE2 : Real.exp (2 * π * t) ≤ E := Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have htt : t ≤ t ^ 2 := by nlinarith
  rw [φ₂₄''_neg_inv_mul_pow_ten (by linarith)]
  have h1 : ‖w ^ 2 * φ₂₄'' w‖ ≤ (2 * t) ^ 2 * A := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2) hφ (norm_nonneg _)
      (by positivity)
  have h2 : ‖w * φ₂₄₁'' w‖ ≤ (2 * t) * (B * Real.exp (2 * π * t)) := by
    rw [norm_mul]
    exact mul_le_mul hw_norm hφ₁ (norm_nonneg _) (by positivity)
  have h3 : A * t ^ 2 ≤ A * (t ^ 2 * E) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hE1) hA
  have h4 : B * (t * Real.exp (2 * π * t)) ≤ B * (t ^ 2 * E) :=
    mul_le_mul_of_nonneg_left (mul_le_mul htt hE2 (Real.exp_pos _).le (by positivity)) hB
  have h5 : D * E ≤ D * (t ^ 2 * E) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ht2) hD
  calc ‖w ^ 2 * φ₂₄'' w + w * φ₂₄₁'' w + φ₂₄₂'' w‖
        ≤ ‖w ^ 2 * φ₂₄'' w‖ + ‖w * φ₂₄₁'' w‖ + ‖φ₂₄₂'' w‖ := norm_add₃_le
    _ ≤ (2 * t) ^ 2 * A + (2 * t) * (B * Real.exp (2 * π * t)) + D * E := by
        gcongr
    _ ≤ (4 * A + 2 * B + D) * (t ^ 2 * E) := by nlinarith

/-- Let $K, u, t$ be real with $t \ge 1$, and suppose
$\lvert \varphi(-1/w)\, w^{10}\rvert \le K (\operatorname{Im} w)^2 e^{4\pi \operatorname{Im} w}$
for every $w$ with $\operatorname{Im} w \ge 1$ and $\lvert \operatorname{Re} w\rvert \le 1$, where
$\varphi$ is `φ₂₄''`. Then for $w, z \in \mathbb{C}$ with
$\operatorname{Im} w = \operatorname{Im} z = t$
and $\lvert \operatorname{Re} w\rvert \le 1$,
$\lvert \varphi(-1/w)\, w^{10} e^{\pi i u z}\rvert \le K\, t^2 e^{-\pi (u - 4) t}$. -/
public lemma norm_strip_le₂₄ {K u t : ℝ}
    (hK : ∀ w : ℂ, 1 ≤ w.im → |w.re| ≤ 1 →
      ‖φ₂₄'' (-1 / w) * w ^ 10‖ ≤ K * (w.im ^ 2 * Real.exp (4 * π * w.im)))
    {w z : ℂ} (hwt : w.im = t) (hzt : z.im = t) (hwre : |w.re| ≤ 1) (ht : 1 ≤ t) :
    ‖φ₂₄'' (-1 / w) * w ^ 10 * cexp ((π : ℂ) * I * (u : ℂ) * z)‖ ≤
      K * (t ^ 2 * Real.exp (-(π * (u - 4)) * t)) := by
  rw [norm_mul, norm_cexp_pi_I_ofReal_mul, hzt]
  have h := hK w (hwt ▸ ht) hwre
  rw [hwt] at h
  calc ‖φ₂₄'' (-1 / w) * w ^ 10‖ * Real.exp (-π * u * t)
        ≤ K * (t ^ 2 * Real.exp (4 * π * t)) * Real.exp (-π * u * t) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = K * (t ^ 2 * (Real.exp (4 * π * t) * Real.exp (-π * u * t))) := by ring
    _ = K * (t ^ 2 * Real.exp (-(π * (u - 4)) * t)) := by rw [exp_mul_exp_neg_pi_mul]

/-- Integrability of `Φ₆'` along the imaginary axis `t > 1`, for `u > 0`. -/
private lemma integrableOn_Φ₆'_imag_axis₂₄ {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => Φ₆' u ((t : ℂ) * I)) (Ioi 1) := by
  obtain ⟨C₀, hC₀, hC₀b⟩ := exists_pos_norm_φ₂₄''_le
  have hb : 0 < π * (u + 2) := by nlinarith [Real.pi_pos]
  refine Integrable.mono' (μ := volume.restrict (Ioi 1))
    ((exp_neg_integrableOn_Ioi 1 hb).const_mul C₀)
    ((((Φ₆'_contDiffOn_ℂ (r := u)).continuousOn.comp (by fun_prop)
      (fun t ht => by simpa using lt_trans zero_lt_one ht :
        MapsTo (fun t : ℝ => (t : ℂ) * I) (Ioi 1) {z : ℂ | 0 < z.im}))).aestronglyMeasurable
      measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => ?_
  have him : ((t : ℂ) * I).im = t := by simp
  simp only [Φ₆']
  rw [norm_mul, norm_cexp_pi_I_ofReal_mul, him]
  calc ‖φ₂₄'' ((t : ℂ) * I)‖ * Real.exp (-π * u * t)
        ≤ (C₀ * Real.exp (-2 * π * t)) * Real.exp (-π * u * t) :=
          mul_le_mul_of_nonneg_right (by simpa [him] using hC₀b ((t : ℂ) * I) (by
            rw [him]; linarith)) (Real.exp_pos _).le
    _ = C₀ * Real.exp (-(π * (u + 2)) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- For $u > 4$, the function $t \mapsto \Phi_5'(u)(ti)$ is integrable on $(1, \infty)$, where
$\Phi_5'(u)(z) = \varphi(-1/z)\, z^{10} e^{\pi i u z}$ is `Φ₅' u`. -/
public lemma integrableOn_Φ₅'_imag_axis₂₄ {u : ℝ} (hu : 4 < u) :
    IntegrableOn (fun t : ℝ => Φ₅' u ((t : ℂ) * I)) (Ioi 1) :=
  ((aLaplaceIntegrand₂₄_integrableOn hu).mono_set (Ioi_subset_Ioi zero_le_one)).neg.congr_fun
    (fun t _ => by simp [Φ₅'_imag_axis₂₄, aLaplaceIntegrand₂₄]) measurableSet_Ioi

/-- For $u > 4$, the function $t \mapsto \Phi_2'(u)(ti)$ is integrable on $(1, \infty)$, where
$\Phi_2'(u)(z) = \varphi(-1/(z+1))\, (z+1)^{10} e^{\pi i u z}$ is `Φ₂' u`. -/
public lemma integrableOn_Φ₂'_imag_axis₂₄ {u : ℝ} (hu : 4 < u) :
    IntegrableOn (fun t : ℝ => Φ₂' u ((t : ℂ) * I)) (Ioi 1) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_norm_φ₂₄''_neg_inv_mul_pow_ten
  refine Integrable.mono' (μ := volume.restrict (Ioi 1))
    ((MagicFunction.g.CohnElkies.IntegralReps.integrableOn_sq_mul_exp_neg
      1 (π * (u - 4)) (mul_pos Real.pi_pos (by linarith))).const_mul K)
    ((((Φ₁'_contDiffOn_ℂ (r := u)).continuousOn.comp (by fun_prop)
      (fun t ht => by simpa using lt_trans zero_lt_one ht :
        MapsTo (fun t : ℝ => (t : ℂ) * I) (Ioi 1) {z : ℂ | 0 < z.im}))).aestronglyMeasurable
      measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => ?_
  have h := norm_strip_le₂₄ (u := u) hK (w := (t : ℂ) * I + 1) (z := (t : ℂ) * I)
    (by simp) (by simp) (by simp) ht.le
  simpa [Φ₂', Φ₁', mul_assoc] using h

/-- For $u > 4$, the function $t \mapsto \Phi_4'(u)(ti)$ is integrable on $(1, \infty)$, where
$\Phi_4'(u)(z) = \varphi(-1/(z-1))\, (z-1)^{10} e^{\pi i u z}$ is `Φ₄' u`. -/
public lemma integrableOn_Φ₄'_imag_axis₂₄ {u : ℝ} (hu : 4 < u) :
    IntegrableOn (fun t : ℝ => Φ₄' u ((t : ℂ) * I)) (Ioi 1) := by
  have hcomb : IntegrableOn (fun t : ℝ => (2 : ℂ) * Φ₆' u ((t : ℂ) * I) - Φ₂' u ((t : ℂ) * I) +
      (2 : ℂ) * Φ₅' u ((t : ℂ) * I)) (Ioi 1) :=
    (((integrableOn_Φ₆'_imag_axis₂₄ (by linarith : (0 : ℝ) < u)).const_mul (2 : ℂ)).sub
      (integrableOn_Φ₂'_imag_axis₂₄ hu)).add ((integrableOn_Φ₅'_imag_axis₂₄ hu).const_mul 2)
  refine hcomb.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have hfd := Φ_finite_difference_imag_axis₂₄ (u := u) (lt_trans zero_lt_one ht)
  linear_combination -hfd

end

end MathlibExt.Geometry.SpherePacking.Dim24
