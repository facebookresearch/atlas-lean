/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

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

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.LaplaceBComplex
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.AnotherIntegralA

/-!
# The "another integral" representation of `b₂₄'`

Subtracting from `ψ_I(it)` its growing part `2e^{4πt} - 464e^{2πt} + 172128`, whose Laplace
transform is `2/(π(u-4)) - 464/(π(u-2)) + 172128/(πu)`, Cohn, Kumar, Miller, Radchenko and
Viazovska obtain [CKMRV, p. 10]
`b(u) = -4i sin²(πu/2) (2/(π(u-4)) - 464/(π(u-2)) + 172128/(πu)
  + ∫₀^∞ (ψ_I(it) - 2e^{4πt} + 464e^{2πt} - 172128) e^{-πut} dt)`,
first for `u > 4` from (3.5) and then for all `u > 0` with `u ∉ {2, 4}` by analytic
continuation, since the remainder is `O(e^{-πt})`.

## Main definitions

* `ψITilde₂₄`: the Laplace transform of the growing part of `ψ_I(it)`.

## Main statements

* `bAnotherIntegrand₂₄_integrableOn`: the remainder integral converges for `u ≥ 0`.
* `b₂₄Radial_eq_another_integral`: [CKMRV, p. 10] for `u > 0`, `u ∉ {2, 4}`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 3.
-/

open Complex (rightHalfPlane)

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped Topology
open Complex Real MeasureTheory Filter Set b.RealIntegrals
open MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies (integral_exp_neg_pi_mul_Ioi)
open MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies.IntegralReps
  (analyticOnNhd_integral_base_exp)

noncomputable section

/-- The rational function of [CKMRV, p. 10], of a complex variable $u$:

$$\tilde\psi_I(u) = \frac{2}{\pi (u-4)} - \frac{464}{\pi (u-2)} + \frac{172128}{\pi u},$$

with Lean's convention $x/0 = 0$ at $u \in \{0, 2, 4\}$. -/
@[expose] public def ψITilde₂₄ (u : ℂ) : ℂ :=
  2 / (π * (u - 4)) - 464 / (π * (u - 2)) + 172128 / (π * u)

/-- The remainder of [CKMRV, p. 10]: for real $t$,
$\psi_I(it) - 2e^{4\pi t} + 464 e^{2\pi t} - 172128$, where $\psi_I$ (`ψI₂₄`) is extended by $0$
outside $\mathbb{H}$. -/
@[expose] public def bAnotherBase₂₄ (t : ℝ) : ℂ :=
  ψI₂₄' (I * t) - 2 * Real.exp (4 * π * t) + 464 * Real.exp (2 * π * t) - 172128

/-- The remainder is continuous on `(0, ∞)`. -/
private lemma continuousOn_bAnotherBase₂₄ : ContinuousOn bAnotherBase₂₄ (Ioi 0) := by
  unfold bAnotherBase₂₄
  have := continuousOn_ψI₂₄'_I_mul
  fun_prop

/-- For real $u \ge 0$, the function
$t \mapsto \big(\psi_I(it) - 2e^{4\pi t} + 464 e^{2\pi t} - 172128\big) e^{-\pi u t}$ is integrable
on $(0, \infty)$, where $\psi_I$ (`ψI₂₄`) is extended by $0$ outside $\mathbb{H}$
[CKMRV, p. 10]. -/
public lemma bAnotherIntegrand₂₄_integrableOn {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun t : ℝ => bAnotherBase₂₄ t * (Real.exp (-π * u * t) : ℂ)) (Ioi 0) := by
  obtain ⟨C₀, hC₀⟩ := exists_bound_psiI_I_mul_small
  obtain ⟨C, hC⟩ := exists_bound_psiI_sub_main
  have hmc : Continuous fun t : ℝ =>
      (2 * Real.exp (4 * π * t) - 464 * Real.exp (2 * π * t) + 172128 : ℂ) := by fun_prop
  obtain ⟨Mm, hMm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hmc.continuousOn
  refine integrableOn_Ioi_mul_exp_of_bounds (M := max C₀ 0 + Mm) (C := C) (c := -π)
    continuousOn_bAnotherBase₂₄ ?_ (fun t ht => ?_) hu (by nlinarith [Real.pi_pos])
  · intro t ht
    have hsplit : bAnotherBase₂₄ t = ψI₂₄' (I * t) -
        (2 * Real.exp (4 * π * t) - 464 * Real.exp (2 * π * t) + 172128 : ℂ) := by
      simp only [bAnotherBase₂₄]; ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hMm t ⟨ht.1.le, ht.2⟩))
    refine (hC₀ t ht.1 (by linarith [ht.2])).trans ?_
    have h1 : t ^ 10 * Real.exp (-π / t) ≤ 1 :=
      (mul_le_mul (pow_le_one₀ ht.1.le ht.2)
        (Real.exp_le_one_iff.2 (by have := div_pos Real.pi_pos ht.1; linarith [neg_div t π]))
        (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    calc C₀ * t ^ 10 * Real.exp (-π / t) ≤ max C₀ 0 * (t ^ 10 * Real.exp (-π / t)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₀ 0 * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ = max C₀ 0 := mul_one _
  · have h := hC t ht
    have hsplit : bAnotherBase₂₄ t = ψI₂₄' (I * t) -
        ((2 * Real.exp (4 * π * t) - 464 * Real.exp (2 * π * t) + 172128 : ℝ) : ℂ) := by
      simp only [bAnotherBase₂₄]; push_cast; ring
    rw [hsplit, show -π * t = -π * t from rfl]
    simpa [neg_mul] using h

/-- `(2e^{4πt} - 464e^{2πt} + 172128) e^{-πut}` is integrable on `(0, ∞)` for `u > 4`, with
integral `ψITilde₂₄ u`. -/
private lemma integral_ψIMain_mul_exp {u : ℝ} (hu : 4 < u) :
    Integrable (fun t : ℝ => (2 * Real.exp (4 * π * t) - 464 * Real.exp (2 * π * t) + 172128) *
        Real.exp (-π * u * t)) (volume.restrict (Ioi 0)) ∧
      ((∫ t in Ioi (0 : ℝ), (2 * Real.exp (4 * π * t) - 464 * Real.exp (2 * π * t) + 172128) *
        Real.exp (-π * u * t) : ℝ) : ℂ) = ψITilde₂₄ u := by
  have hu4 : 0 < u - 4 := by linarith
  have hu2 : 0 < u - 2 := by linarith
  have hu0 : 0 < u := by linarith
  set E : ℝ → ℝ → ℝ := fun v t => Real.exp (-π * v * t) with hE
  have hEint : ∀ v : ℝ, 0 < v → Integrable (E v) (volume.restrict (Ioi 0)) := fun v hv =>
    Integrable.of_integral_ne_zero (by
      rw [show (∫ t, E v t ∂(volume.restrict (Ioi 0))) = 1 / (π * v) from
        integral_exp_neg_pi_mul_Ioi hv]
      exact one_div_ne_zero (mul_pos Real.pi_pos hv).ne')
  have hpt : (fun t : ℝ => (2 * Real.exp (4 * π * t) - 464 * Real.exp (2 * π * t) + 172128) *
      Real.exp (-π * u * t)) =
        fun t => 2 * E (u - 4) t + (-464) * E (u - 2) t + 172128 * E u t := by
    funext t
    have h4 : Real.exp (4 * π * t) * Real.exp (-π * u * t) = Real.exp (-π * (u - 4) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (2 * π * t) * Real.exp (-π * u * t) = Real.exp (-π * (u - 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hE]
    linear_combination 2 * h4 - 464 * h2
  have i1 := (hEint _ hu4).const_mul 2
  have i2 := (hEint _ hu2).const_mul (-464)
  have i3 := (hEint _ hu0).const_mul 172128
  have j2 : Integrable (fun t => 2 * E (u - 4) t + (-464) * E (u - 2) t)
      (volume.restrict (Ioi 0)) := i1.add i2
  have j3 : Integrable (fun t => 2 * E (u - 4) t + (-464) * E (u - 2) t + 172128 * E u t)
      (volume.restrict (Ioi 0)) := j2.add i3
  refine ⟨hpt ▸ j3, ?_⟩
  rw [hpt, integral_add j2 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul,
    show (∫ t, E (u - 4) t ∂(volume.restrict (Ioi 0))) = 1 / (π * (u - 4)) from
      integral_exp_neg_pi_mul_Ioi hu4,
    show (∫ t, E (u - 2) t ∂(volume.restrict (Ioi 0))) = 1 / (π * (u - 2)) from
      integral_exp_neg_pi_mul_Ioi hu2,
    show (∫ t, E u t ∂(volume.restrict (Ioi 0))) = 1 / (π * u) from
      integral_exp_neg_pi_mul_Ioi hu0]
  simp only [ψITilde₂₄]
  push_cast
  ring

private lemma b₂₄Radial_eq_another_integral_of_gt {u : ℝ} (hu : 4 < u) :
    b₂₄' u = -4 * I * (Real.sin (π * u / 2)) ^ 2 *
      (ψITilde₂₄ u + ∫ t in Ioi (0 : ℝ), bAnotherBase₂₄ t * Real.exp (-π * u * t)) := by
  obtain ⟨hmint, hmval⟩ := integral_ψIMain_mul_exp hu
  set m : ℝ → ℝ := fun t => 2 * Real.exp (4 * π * t) - 464 * Real.exp (2 * π * t) + 172128
  have hmintC : Integrable (fun t : ℝ => ((m t : ℝ) : ℂ) * (Real.exp (-π * u * t) : ℂ))
      (volume.restrict (Ioi 0)) := by
    simpa [m] using hmint.ofReal (𝕜 := ℂ)
  have hbint := bAnotherIntegrand₂₄_integrableOn (u := u) (by linarith)
  have hsplit : (∫ t in Ioi (0 : ℝ), ψI₂₄' (I * t) * Real.exp (-π * u * t)) =
      (∫ t in Ioi (0 : ℝ), bAnotherBase₂₄ t * Real.exp (-π * u * t)) +
        ∫ t in Ioi (0 : ℝ), ((m t : ℝ) : ℂ) * (Real.exp (-π * u * t) : ℂ) := by
    rw [← integral_add hbint hmintC]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [bAnotherBase₂₄, m]; push_cast; ring
  have hmC : (∫ t in Ioi (0 : ℝ), ((m t : ℝ) : ℂ) * (Real.exp (-π * u * t) : ℂ)) =
      ψITilde₂₄ u := by
    rw [← hmval]; simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
  rw [b₂₄Radial_eq_laplace u hu, hsplit, hmC]
  ring

/-- The "another integral" of `b₂₄'` with a complex parameter. -/
private def bAnotherIntegralC₂₄ (u : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), bAnotherBase₂₄ t * cexp (-(π : ℂ) * u * (t : ℂ))

private lemma bAnotherIntegralC₂₄_analyticOnNhd :
    AnalyticOnNhd ℂ bAnotherIntegralC₂₄ rightHalfPlane :=
  analyticOnNhd_integral_base_exp continuousOn_bAnotherBase₂₄
    fun _ hu => bAnotherIntegrand₂₄_integrableOn hu.le

private lemma bAnotherIntegralC₂₄_ofReal (u : ℝ) :
    bAnotherIntegralC₂₄ u = ∫ t in Ioi (0 : ℝ), bAnotherBase₂₄ t * Real.exp (-π * u * t) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [Complex.ofReal_exp]; push_cast; ring_nf

private lemma ψITilde₂₄_analyticOnNhd :
    AnalyticOnNhd ℂ ψITilde₂₄ (rightHalfPlaneMinus {2, 4}) := by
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
      AnalyticOnNhd ℂ (fun u => c / (π * g u)) (rightHalfPlaneMinus {2, 4}) :=
    fun c g hg hg0 => analyticOnNhd_const.div (analyticOnNhd_const.mul hg)
      fun u hu => mul_ne_zero hπ (hg0 u hu)
  exact ((hc _ _ (analyticOnNhd_id.sub analyticOnNhd_const) fun u hu => (hne u hu).2.2).sub
    (hc _ _ (analyticOnNhd_id.sub analyticOnNhd_const) fun u hu => (hne u hu).2.1)).add
    (hc _ _ analyticOnNhd_id fun u hu => (hne u hu).1)

/-- **"Another integral" representation of `b₂₄'`** [CKMRV, p. 10]: for real $u > 0$ with
$u \ne 2$ and $u \ne 4$, the radial profile $b'_{24}$ (`b₂₄'`) satisfies

$$b'_{24}(u) = -4 i \sin^2\!\left(\frac{\pi u}{2}\right)
\left(\frac{2}{\pi(u-4)} - \frac{464}{\pi(u-2)} + \frac{172128}{\pi u}
+ \int_0^\infty \big(\psi_I(it) - 2e^{4\pi t} + 464 e^{2\pi t} - 172128\big)
e^{-\pi u t}\, dt\right),$$

where $\psi_I$ (`ψI₂₄`) is extended by $0$ outside $\mathbb{H}$. -/
public theorem b₂₄Radial_eq_another_integral {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) (hu4 : u ≠ 4) :
    b₂₄' u = -4 * I * (Real.sin (π * u / 2)) ^ 2 *
      (ψITilde₂₄ u + ∫ t in Set.Ioi (0 : ℝ),
        (ψI₂₄' (I * t) - 2 * Real.exp (4 * π * t) + 464 * Real.exp (2 * π * t) - 172128) *
          Real.exp (-π * u * t)) := by
  have hS : (({2, 4} : Set ℝ)).Finite := by simp
  have huS : u ∉ ({2, 4} : Set ℝ) := by simp [hu2, hu4]
  refine analytic_continuation_of_gt 4 {2, 4} hS
    (rhsC := fun z => -4 * I * Complex.sin (π * z / 2) ^ 2 * (ψITilde₂₄ z + bAnotherIntegralC₂₄ z))
    (rhsR := fun v : ℝ => -4 * I * (Real.sin (π * v / 2)) ^ 2 * (ψITilde₂₄ v +
      ∫ t in Set.Ioi (0 : ℝ),
        (ψI₂₄' (I * t) - 2 * Real.exp (4 * π * t) + 464 * Real.exp (2 * π * t) - 172128) *
          Real.exp (-π * v * t)))
    ⟨bPrimeC₂₄, bPrimeC₂₄_analyticOnNhd.mono (rightHalfPlaneMinus_subset _),
      fun v _ _ => bPrimeC₂₄_ofReal v⟩
    ((analyticOnNhd_const_mul_sinSq_mul (-4 * I) (ψITilde₂₄_analyticOnNhd.add
      (bAnotherIntegralC₂₄_analyticOnNhd.mono (rightHalfPlaneMinus_subset _)))))
    (fun v _ _ => ?_) (fun r hr _ => ?_) hu huS
  · simp only [bAnotherIntegralC₂₄_ofReal, bAnotherBase₂₄, Complex.ofReal_sin, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  · simpa [bAnotherBase₂₄] using b₂₄Radial_eq_another_integral_of_gt hr

end

end MathlibExt.Geometry.SpherePacking.Dim24
