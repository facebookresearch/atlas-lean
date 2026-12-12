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

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.LaplaceAComplex
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.LaplaceAMain

/-!
# The "another integral" representation of `a₂₄'`

Cohn, Kumar, Miller, Radchenko and Viazovska subtract from `t¹⁰ φ(i/t)` its growing part
`p(t) = -(864/π²) e^{4πt} + (725760/π) t e^{2πt} - (2218752/π²) e^{2πt} + (113218560/π) t
- 223140096/π²` [CKMRV, (2.9)], whose Laplace transform is
`p̃(u) = -864/(π³(u-4)) + 725760/(π³(u-2)²) - 2218752/(π³(u-2)) + 113218560/(π³u²)
- 223140096/(π³u)`, and obtain [CKMRV, (2.10)] (with `u = r²`, `r = ‖x‖`)
`a(u) = 4i sin²(πu/2) (p̃(u) + ∫₀^∞ (t¹⁰ φ(i/t) - p(t)) e^{-πut} dt)`,
first for `u > 4` from (2.7) and then for all `u > 0` with `u ∉ {2, 4}` by analytic continuation,
since the remainder `t¹⁰ φ(i/t) - p(t) = O(t² e^{-2πt})` makes the integral analytic on the right
half-plane.

## Main definitions

* `pTilde₂₄`: the Laplace transform `p̃` of `p`, as a function of a complex variable.

## Main statements

* `aAnotherIntegrand₂₄_integrableOn`: the remainder integral converges for `u ≥ 0`.
* `a₂₄Radial_eq_another_integral`: [CKMRV, (2.10)] for `u > 0`, `u ∉ {2, 4}`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
-/

open Complex (rightHalfPlane)

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped Topology
open Complex Real MeasureTheory Filter Set
open MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies
  (integral_exp_neg_pi_mul_Ioi integral_mul_exp_neg_pi_mul_Ioi)
open MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies.IntegralReps
  (analyticOnNhd_integral_base_exp)

noncomputable section

/-- The rational function $\tilde p$ of [CKMRV, p. 6], of a complex variable $u$:

$$\tilde p(u) = -\frac{864}{\pi^3 (u-4)} + \frac{725760}{\pi^3 (u-2)^2}
- \frac{2218752}{\pi^3 (u-2)} + \frac{113218560}{\pi^3 u^2} - \frac{223140096}{\pi^3 u},$$

with Lean's convention $x/0 = 0$ at $u \in \{0, 2, 4\}$. -/
@[expose] public def pTilde₂₄ (u : ℂ) : ℂ :=
  -864 / (π ^ 3 * (u - 4)) + 725760 / (π ^ 3 * (u - 2) ^ 2) - 2218752 / (π ^ 3 * (u - 2)) +
    113218560 / (π ^ 3 * u ^ 2) - 223140096 / (π ^ 3 * u)

/-- The remainder of [CKMRV, (2.9)]: for real $t$, $t^{10} \varphi(i/t) - p(t)$, where $\varphi$
(`φ₂₄`) is extended by $0$ outside $\mathbb{H}$ and

$$p(t) = -\frac{864}{\pi^2} e^{4\pi t} + \frac{725760}{\pi} t e^{2\pi t}
- \frac{2218752}{\pi^2} e^{2\pi t} + \frac{113218560}{\pi} t - \frac{223140096}{\pi^2}$$

is the main term `p₂₄`. -/
@[expose] public def aAnotherBase₂₄ (t : ℝ) : ℂ := (t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t

private lemma continuous_p₂₄ : Continuous p₂₄ := by unfold p₂₄; fun_prop

/-- The remainder `t¹⁰ φ(i/t) - p(t)` is continuous on `(0, ∞)`. -/
private lemma continuousOn_aAnotherBase₂₄ : ContinuousOn aAnotherBase₂₄ (Ioi 0) :=
  ((Complex.continuous_ofReal.continuousOn.pow 10).mul continuousOn_φ₂₄''_I_div).sub
    (Complex.continuous_ofReal.comp continuous_p₂₄).continuousOn

/-- For real $u \ge 0$, the function $t \mapsto \big(t^{10} \varphi(i/t) - p(t)\big) e^{-\pi u t}$
is integrable on $(0, \infty)$, where $t^{10} \varphi(i/t) - p(t)$ is the remainder
`aAnotherBase₂₄` of [CKMRV, (2.9)]. -/
public lemma aAnotherIntegrand₂₄_integrableOn {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun t : ℝ => aAnotherBase₂₄ t * (Real.exp (-π * u * t) : ℂ)) (Ioi 0) := by
  obtain ⟨C₀, hC₀, hC₀b⟩ := exists_pos_norm_φ₂₄''_le
  obtain ⟨C, hC⟩ := exists_bound_t10_phi_sub_p
  obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_p₂₄.continuousOn
  refine integrableOn_Ioi_mul_exp_of_bounds (M := C₀ + Mp) (C := 2 * max C 0)
    (c := 1 - 2 * π) continuousOn_aAnotherBase₂₄ ?_ ?_ hu
    (by have := Real.two_le_pi; nlinarith [mul_nonneg Real.pi_pos.le hu])
  · intro t ht
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      calc t ^ 10 * ‖φ₂₄'' (I / t)‖ ≤ 1 * C₀ :=
            mul_le_mul (pow_le_one₀ ht.1.le ht.2)
              (norm_φ₂₄''_I_div_le_of_le_one hC₀.le hC₀b ht.1 ht.2) (norm_nonneg _) zero_le_one
        _ = C₀ := one_mul _
    · rw [Complex.norm_real]; exact hMp t ⟨ht.1.le, ht.2⟩
  · intro t ht
    have ht0 : 0 ≤ t := by linarith
    have hq : t ^ 2 ≤ 2 * Real.exp t := by
      nlinarith [Real.quadratic_le_exp_of_nonneg ht0]
    have h := hC t ht
    calc ‖aAnotherBase₂₄ t‖ ≤ C * t ^ 2 * Real.exp (-2 * π * t) := h
      _ ≤ max C 0 * (2 * Real.exp t) * Real.exp (-2 * π * t) := by
          gcongr
          · exact le_max_left _ _
      _ = 2 * max C 0 * Real.exp ((1 - 2 * π) * t) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf

/-- `p(t) e^{-πut}` is integrable on `(0, ∞)` for `u > 4`, with integral `p̃(u)`. -/
private lemma integral_p₂₄_mul_exp {u : ℝ} (hu : 4 < u) :
    Integrable (fun t : ℝ => p₂₄ t * Real.exp (-π * u * t)) (volume.restrict (Ioi 0)) ∧
      ((∫ t in Ioi (0 : ℝ), p₂₄ t * Real.exp (-π * u * t) : ℝ) : ℂ) = pTilde₂₄ u := by
  have hu4 : 0 < u - 4 := by linarith
  have hu2 : 0 < u - 2 := by linarith
  have hu0 : 0 < u := by linarith
  set E : ℝ → ℝ → ℝ := fun v t => Real.exp (-π * v * t) with hE
  set T : ℝ → ℝ → ℝ := fun v t => t * Real.exp (-π * v * t) with hT
  have hEint : ∀ v : ℝ, 0 < v → Integrable (E v) (volume.restrict (Ioi 0)) := fun v hv =>
    Integrable.of_integral_ne_zero (by
      rw [show (∫ t, E v t ∂(volume.restrict (Ioi 0))) = 1 / (π * v) from
        integral_exp_neg_pi_mul_Ioi hv]
      exact one_div_ne_zero (mul_pos Real.pi_pos hv).ne')
  have hTint : ∀ v : ℝ, 0 < v → Integrable (T v) (volume.restrict (Ioi 0)) := fun v hv =>
    Integrable.of_integral_ne_zero (by
      rw [show (∫ t, T v t ∂(volume.restrict (Ioi 0))) = 1 / (π * v) ^ 2 from
        integral_mul_exp_neg_pi_mul_Ioi hv]
      exact one_div_ne_zero (pow_ne_zero 2 (mul_pos Real.pi_pos hv).ne'))
  set c1 : ℝ := -(864 / π ^ 2)
  set c2 : ℝ := 725760 / π
  set c3 : ℝ := -(2218752 / π ^ 2)
  set c4 : ℝ := 113218560 / π
  set c5 : ℝ := -(223140096 / π ^ 2)
  have hpt : (fun t : ℝ => p₂₄ t * Real.exp (-π * u * t)) = fun t =>
      c1 * E (u - 4) t + c2 * T (u - 2) t + c3 * E (u - 2) t + c4 * T u t + c5 * E u t := by
    funext t
    have h4 : Real.exp (4 * π * t) * Real.exp (-π * u * t) = Real.exp (-π * (u - 4) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (2 * π * t) * Real.exp (-π * u * t) = Real.exp (-π * (u - 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hE, hT, p₂₄, c1, c2, c3, c4, c5]
    linear_combination -(864 / π ^ 2) * h4 + (725760 / π * t - 2218752 / π ^ 2) * h2
  have i1 := (hEint _ hu4).const_mul c1
  have i2 := (hTint _ hu2).const_mul c2
  have i3 := (hEint _ hu2).const_mul c3
  have i4 := (hTint _ hu0).const_mul c4
  have i5 := (hEint _ hu0).const_mul c5
  have j2 : Integrable (fun t => c1 * E (u - 4) t + c2 * T (u - 2) t)
      (volume.restrict (Ioi 0)) := i1.add i2
  have j3 : Integrable (fun t => c1 * E (u - 4) t + c2 * T (u - 2) t + c3 * E (u - 2) t)
      (volume.restrict (Ioi 0)) := j2.add i3
  have j4 : Integrable (fun t => c1 * E (u - 4) t + c2 * T (u - 2) t + c3 * E (u - 2) t +
      c4 * T u t) (volume.restrict (Ioi 0)) := j3.add i4
  have j5 : Integrable (fun t => c1 * E (u - 4) t + c2 * T (u - 2) t + c3 * E (u - 2) t +
      c4 * T u t + c5 * E u t) (volume.restrict (Ioi 0)) := j4.add i5
  refine ⟨hpt ▸ j5, ?_⟩
  rw [hpt, integral_add j4 i5, integral_add j3 i4,
    integral_add j2 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  rw [show (∫ t, E (u - 4) t ∂(volume.restrict (Ioi 0))) = 1 / (π * (u - 4)) from
      integral_exp_neg_pi_mul_Ioi hu4,
    show (∫ t, E (u - 2) t ∂(volume.restrict (Ioi 0))) = 1 / (π * (u - 2)) from
      integral_exp_neg_pi_mul_Ioi hu2,
    show (∫ t, E u t ∂(volume.restrict (Ioi 0))) = 1 / (π * u) from
      integral_exp_neg_pi_mul_Ioi hu0,
    show (∫ t, T (u - 2) t ∂(volume.restrict (Ioi 0))) = 1 / (π * (u - 2)) ^ 2 from
      integral_mul_exp_neg_pi_mul_Ioi hu2,
    show (∫ t, T u t ∂(volume.restrict (Ioi 0))) = 1 / (π * u) ^ 2 from
      integral_mul_exp_neg_pi_mul_Ioi hu0]
  have hπ : (π : ℂ) ≠ 0 := mod_cast Real.pi_ne_zero
  have h4' : (u : ℂ) - 4 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show u ≠ 4 by linarith)
  have h2' : (u : ℂ) - 2 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show u ≠ 2 by linarith)
  have h0' : (u : ℂ) ≠ 0 := mod_cast hu0.ne'
  simp only [pTilde₂₄, c1, c2, c3, c4, c5]
  push_cast
  field_simp
  ring

/-- The "another integral" representation for `u > 4`, from the Laplace representation. -/
private lemma a₂₄Radial_eq_another_integral_of_gt {u : ℝ} (hu : 4 < u) :
    a₂₄' u = 4 * I * (Real.sin (π * u / 2)) ^ 2 *
      (pTilde₂₄ u + ∫ t in Ioi (0 : ℝ), aAnotherBase₂₄ t * Real.exp (-π * u * t)) := by
  obtain ⟨hpint, hpval⟩ := integral_p₂₄_mul_exp hu
  have hpintC : Integrable (fun t : ℝ => ((p₂₄ t : ℝ) : ℂ) * (Real.exp (-π * u * t) : ℂ))
      (volume.restrict (Ioi 0)) := by
    simpa using hpint.ofReal (𝕜 := ℂ)
  have hbint := aAnotherIntegrand₂₄_integrableOn (u := u) (by linarith)
  have hsplit : (∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ 10 * φ₂₄'' (I / t)) * Real.exp (-π * u * t)) =
      (∫ t in Ioi (0 : ℝ), aAnotherBase₂₄ t * Real.exp (-π * u * t)) +
        ∫ t in Ioi (0 : ℝ), ((p₂₄ t : ℝ) : ℂ) * (Real.exp (-π * u * t) : ℂ) := by
    rw [← integral_add hbint hpintC]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [aAnotherBase₂₄]; ring
  have hpC : (∫ t in Ioi (0 : ℝ), ((p₂₄ t : ℝ) : ℂ) * (Real.exp (-π * u * t) : ℂ)) =
      pTilde₂₄ u := by
    rw [← hpval]; simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
  rw [a₂₄Radial_eq_laplace u hu, hsplit, hpC]
  ring

/-- The "another integral" of `a₂₄'` with a complex parameter. -/
private def aAnotherIntegralC₂₄ (u : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), aAnotherBase₂₄ t * cexp (-(π : ℂ) * u * (t : ℂ))

private lemma aAnotherIntegralC₂₄_analyticOnNhd :
    AnalyticOnNhd ℂ aAnotherIntegralC₂₄ rightHalfPlane :=
  analyticOnNhd_integral_base_exp continuousOn_aAnotherBase₂₄
    fun _ hu => aAnotherIntegrand₂₄_integrableOn hu.le

private lemma aAnotherIntegralC₂₄_ofReal (u : ℝ) :
    aAnotherIntegralC₂₄ u = ∫ t in Ioi (0 : ℝ), aAnotherBase₂₄ t * Real.exp (-π * u * t) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [Complex.ofReal_exp]; push_cast; ring_nf

/-- `p̃` is analytic away from `0`, `2`, `4`, in particular on `rightHalfPlaneMinus {2, 4}`. -/
private lemma pTilde₂₄_analyticOnNhd : AnalyticOnNhd ℂ pTilde₂₄ (rightHalfPlaneMinus {2, 4}) := by
  have hπ : (π : ℂ) ≠ 0 := mod_cast Real.pi_ne_zero
  have hne : ∀ u ∈ rightHalfPlaneMinus {2, 4}, u ≠ 0 ∧ u - 2 ≠ 0 ∧ u - 4 ≠ 0 := by
    rintro u ⟨hu, hS⟩
    have hre : 0 < u.re := by simpa [rightHalfPlane] using hu
    refine ⟨fun h => by simp [h] at hre, fun h => hS ⟨2, by simp, ?_⟩,
      fun h => hS ⟨4, by simp, ?_⟩⟩
    · rw [sub_eq_zero] at h; rw [h]; norm_num
    · rw [sub_eq_zero] at h; rw [h]; norm_num
  have hc : ∀ (c : ℂ) (g : ℂ → ℂ), AnalyticOnNhd ℂ g (rightHalfPlaneMinus {2, 4}) →
      (∀ u ∈ rightHalfPlaneMinus {2, 4}, g u ≠ 0) →
      AnalyticOnNhd ℂ (fun u => c / (π ^ 3 * g u)) (rightHalfPlaneMinus {2, 4}) :=
    fun c g hg hg0 => analyticOnNhd_const.div (analyticOnNhd_const.mul hg)
      fun u hu => mul_ne_zero (pow_ne_zero _ hπ) (hg0 u hu)
  exact ((((hc _ _ (analyticOnNhd_id.sub analyticOnNhd_const) fun u hu => (hne u hu).2.2).add
    (hc _ _ ((analyticOnNhd_id.sub analyticOnNhd_const).pow 2) fun u hu =>
      pow_ne_zero _ (hne u hu).2.1)).sub
    (hc _ _ (analyticOnNhd_id.sub analyticOnNhd_const) fun u hu => (hne u hu).2.1)).add
    (hc _ _ (analyticOnNhd_id.pow 2) fun u hu => pow_ne_zero _ (hne u hu).1)).sub
    (hc _ _ analyticOnNhd_id fun u hu => (hne u hu).1)

/-- **"Another integral" representation of `a₂₄'`** [CKMRV, (2.10)]: for real $u > 0$ with
$u \ne 2$ and $u \ne 4$, the radial profile $a'_{24}$ (`a₂₄'`) satisfies

$$a'_{24}(u) = 4 i \sin^2\!\left(\frac{\pi u}{2}\right)
\left(\tilde p(u) + \int_0^\infty \big(t^{10} \varphi(i/t) - p(t)\big) e^{-\pi u t}\, dt\right),$$

where $\varphi$ (`φ₂₄`) is extended by $0$ outside $\mathbb{H}$, $p$ is the main term `p₂₄` of
[CKMRV, (2.9)] and $\tilde p$ is `pTilde₂₄`. -/
public theorem a₂₄Radial_eq_another_integral {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) (hu4 : u ≠ 4) :
    a₂₄' u = 4 * I * (Real.sin (π * u / 2)) ^ 2 *
      (pTilde₂₄ u + ∫ t in Set.Ioi (0 : ℝ),
        ((t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t) * Real.exp (-π * u * t)) := by
  have hS : (({2, 4} : Set ℝ)).Finite := by simp
  have huS : u ∉ ({2, 4} : Set ℝ) := by simp [hu2, hu4]
  refine analytic_continuation_of_gt 4 {2, 4} hS
    (rhsC := fun z => 4 * I * Complex.sin (π * z / 2) ^ 2 * (pTilde₂₄ z + aAnotherIntegralC₂₄ z))
    (rhsR := fun v : ℝ => 4 * I * (Real.sin (π * v / 2)) ^ 2 * (pTilde₂₄ v +
      ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t) * Real.exp (-π * v * t)))
    ⟨aPrimeC₂₄, aPrimeC₂₄_analyticOnNhd.mono (rightHalfPlaneMinus_subset _),
      fun v _ _ => aPrimeC₂₄_ofReal v⟩
    ((analyticOnNhd_const_mul_sinSq_mul (4 * I) (pTilde₂₄_analyticOnNhd.add
      (aAnotherIntegralC₂₄_analyticOnNhd.mono (rightHalfPlaneMinus_subset _)))))
    (fun v _ _ => ?_) (fun r hr _ => ?_) hu huS
  · simp only [aAnotherIntegralC₂₄_ofReal, aAnotherBase₂₄, Complex.ofReal_sin, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  · simpa [aAnotherBase₂₄] using a₂₄Radial_eq_another_integral_of_gt hr

end

end MathlibExt.Geometry.SpherePacking.Dim24
