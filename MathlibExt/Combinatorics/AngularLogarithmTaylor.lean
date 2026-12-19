/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import MathlibExt.Analysis.Complex.HaymanAdmissibility
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv


/-!
# Angular Taylor expansion of the logarithm

This module proves the fixed-radius cubic remainder for the angular expansion of the
principal logarithm of a holomorphic function that is positive on a real neighbourhood.

## Main results

* `MetaMathlibExt.hayman_angular_logarithm_taylor` identifies the linear and quadratic
  coefficients with the Hayman auxiliary functions.

The private helper `MetaMathlibExt.deriv_im_eq_zero` identifies real derivatives along the
real axis.

## References

Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge
University Press (2009), §VIII.5.1, equations (46)–(48), p. 564,
https://ac.cs.princeton.edu/home/AC.pdf.
-/

@[expose] public section

namespace MetaMathlibExt

open scoped Topology

private lemma deriv_im_eq_zero (f : ℂ → ℂ) (r : ℝ)
    (hf : DifferentiableAt ℂ f (r : ℂ))
    (hreal : ∀ᶠ x : ℝ in 𝓝 r, (f (x : ℂ)).im = 0) :
    (deriv f (r : ℂ)).im = 0 := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hf.hasDerivAt.comp_ofReal
  exact hd.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hreal)

/-- **Angular Taylor expansion of the logarithm.** Let $G$ be holomorphic on the disc
$|z| < \rho$, let $0 < r < \rho$, and suppose $G$ takes positive real values on a real
neighbourhood of $r$. For fixed $r$ and real $\theta \to 0$,
$$\log G(re^{i\theta}) = \log G(r) + i\theta a(r)
  - \tfrac12\theta^2 b(r) + O(\theta^3),$$
where $a$ and $b$ are the Hayman auxiliary functions. The complex-valued remainder is
bounded in norm by a constant times $|\theta|^3$ near zero.

Here `Complex.log` represents the local holomorphic logarithm normalized by the real
logarithm of $G(r)$: positivity at $r$ and continuity keep $G$ in the slit plane locally.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge
University Press (2009), §VIII.5.1, equations (46)–(48), p. 564,
https://ac.cs.princeton.edu/home/AC.pdf. -/
public theorem hayman_angular_logarithm_taylor
    (G : ℂ → ℂ) (ρ r : ℝ)
    (hG : AnalyticOn ℂ G (Metric.ball (0 : ℂ) ρ))
    (hr : 0 < r) (hrρ : r < ρ)
    (hpos : ∀ᶠ x : ℝ in 𝓝 r, 0 < (G (x : ℂ)).re ∧ (G (x : ℂ)).im = 0) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun θ : ℝ =>
        Complex.log (G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) -
          (Complex.log (G (r : ℂ)) + Complex.I * (θ : ℂ) *
            (haymanAuxiliaryA G r : ℂ) - ((θ ^ 2 * haymanAuxiliaryB G r / 2 : ℝ) : ℂ)))
      (fun θ : ℝ => θ ^ 3) := by
  have hrball : (r : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    simpa [Metric.mem_ball, abs_of_pos hr] using hrρ
  have hGa : AnalyticAt ℂ G (r : ℂ) :=
    (Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp hG) _ hrball
  have hpr := hpos.self_of_nhds
  have hne : G (r : ℂ) ≠ 0 := by
    intro h
    simpa [h] using hpr.1
  have hslit : G (r : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hpr.1)
  let H : ℂ → ℂ := fun z => z * deriv G z / G z
  have hHa : AnalyticAt ℂ H (r : ℂ) := (analyticAt_id.mul hGa.deriv).div hGa hne
  have hGnear : ∀ᶠ x : ℝ in 𝓝 r, AnalyticAt ℂ G (x : ℂ) :=
    Complex.continuous_ofReal.continuousAt.eventually hGa.eventually_analyticAt
  have hHreal : ∀ᶠ x : ℝ in 𝓝 r, (H (x : ℂ)).im = 0 := by
    filter_upwards [hGnear, hpos, hpos.eventually_nhds] with x hx hp hpx
    have hd : (deriv G (x : ℂ)).im = 0 :=
      deriv_im_eq_zero G x hx.differentiableAt (hpx.mono fun _ h => h.2)
    simp [H, Complex.div_im, Complex.mul_im, hp.2, hd]
  have hH0 : H (r : ℂ) = (haymanAuxiliaryA G r : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using hHreal.self_of_nhds
  have hHd : deriv H (r : ℂ) = ((deriv H (r : ℂ)).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using deriv_im_eq_zero H r hHa.differentiableAt hHreal
  have hA : deriv (haymanAuxiliaryA G) r = (deriv H (r : ℂ)).re :=
    hHa.differentiableAt.hasDerivAt.real_of_complex.deriv
  have hB : (haymanAuxiliaryB G r : ℂ) = (r : ℂ) * deriv H (r : ℂ) := by
    rw [haymanAuxiliaryB, Complex.ofReal_mul, hA, ← hHd]
  let c : ℂ → ℂ := fun z => (r : ℂ) * Complex.exp (Complex.I * z)
  have hc0 : c 0 = (r : ℂ) := by simp [c]
  have hca : AnalyticAt ℂ c 0 := by
    exact analyticAt_const.mul (analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id))
  have hcd (z : ℂ) : HasDerivAt c (Complex.I * c z) z := by
    convert (((hasDerivAt_id z).const_mul Complex.I).cexp).const_mul (r : ℂ) using 1 <;>
      simp only [c, id_eq, mul_one]; ring
  let F : ℂ → ℂ := fun z => Complex.log (G (c z))
  have hFa : AnalyticAt ℂ F 0 := by
    exact (hc0 ▸ hGa.clog hslit).comp hca
  have hFnear : deriv F =ᶠ[𝓝 0] fun z => Complex.I * H (c z) := by
    have hGn : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ G (c z) :=
      hca.continuousAt.eventually (hc0 ▸ hGa.eventually_analyticAt)
    have hsn : ∀ᶠ z in 𝓝 (0 : ℂ), G (c z) ∈ Complex.slitPlane :=
      ((hc0 ▸ hGa).continuousAt.comp hca.continuousAt).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by simpa only [Function.comp_def, hc0] using hslit))
    filter_upwards [hGn, hsn] with z hz hs
    change deriv (fun z => Complex.log (G (c z))) z = _
    have hd := ((hz.differentiableAt.hasDerivAt.comp z (hcd z)).clog hs).deriv
    simp only [Function.comp_def] at hd
    rw [hd]
    dsimp [H]
    ring
  have hF1 : deriv F 0 = Complex.I * (haymanAuxiliaryA G r : ℂ) := by
    rw [hFnear.eq_of_nhds, hc0, hH0]
  have hF2 : iteratedDeriv 2 F 0 = -(haymanAuxiliaryB G r : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hFnear.deriv_eq]
    have hd := ((hc0 ▸ hHa).differentiableAt.hasDerivAt.comp 0 (hcd 0)).const_mul
      Complex.I
    have hd' := hd.deriv
    simp only [Function.comp_def] at hd'
    rw [hd', hc0, hB]
    calc
      Complex.I * (deriv H (r : ℂ) * (Complex.I * (r : ℂ))) =
          (Complex.I * Complex.I) * ((r : ℂ) * deriv H (r : ℂ)) := by ring
      _ = -((r : ℂ) * deriv H (r : ℂ)) := by rw [Complex.I_mul_I, neg_one_mul]
  have ht := (hFa.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3).comp_tendsto
    (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)))
  have hp (θ : ℝ) :
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => iteratedDeriv n F 0 / n.factorial)).partialSum 3 (θ : ℂ) =
        Complex.log (G (r : ℂ)) + Complex.I * (θ : ℂ) *
          (haymanAuxiliaryA G r : ℂ) - ((θ ^ 2 * haymanAuxiliaryB G r / 2 : ℝ) : ℂ) := by
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      iteratedDeriv_zero, iteratedDeriv_one,
      hF1, hF2, F, hc0, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have ht' : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun θ : ℝ => F (0 + (θ : ℂ)) -
        (FormalMultilinearSeries.ofScalars ℂ
          (fun n => iteratedDeriv n F 0 / n.factorial)).partialSum 3 (θ : ℂ))
      (fun θ : ℝ => ‖θ‖ ^ 3) := by
    simpa only [Function.comp_def, Complex.norm_real, ← Real.norm_eq_abs] using ht
  simpa only [zero_add, hp, F, c, ← norm_pow, Asymptotics.isBigO_norm_right] using ht'

end MetaMathlibExt
