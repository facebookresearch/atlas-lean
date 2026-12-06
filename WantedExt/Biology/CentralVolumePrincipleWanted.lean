/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.CDF

/-! # Tracer kinetics and the central volume principle -/

@[expose] public section

namespace WantedExt.Biology.CentralVolumePrincipleWanted

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-- The central volume principle for a conservative, causal, linear time-invariant tracer
model with constant positive flow. `q`, `cin`, and `cout` describe an ordinary input started
with no tracer. `RF` is the causal impulse response, with `RF 0` its right-hand initial value;
its convolution representation encodes the linear time-invariant model.

The transit-time law `μ` describes molecules that eventually leave the distribution region.
For unit-step input its outlet concentration is `cdf μ t`, so `hstep_balance` is Fick's
principle for the step response. `hvolume` identifies the limiting unit-step tracer content
with distribution volume, rather than treating volume as unrelated model data.

This states the density regime explicitly: `μ` has a nonnegative density `h`, continuous
at positive times, and an integrable transit time. Continuity of the ordinary concentration
curves and of the impulse response on nonnegative times supplies the calculus regularity.
There is no instantaneous transit. The normalized residue is the strict survival probability
`μ.real (Ioi t)`, complementary to the CDF using transit times at most `t`. Its derivative
identifies the density at positive times, both mean-transit-time integrals are finite, and
flow equals volume divided by the strictly positive mean transit time.

Source: M. Jerosch-Herold, "Quantification of myocardial perfusion by cardiovascular magnetic
resonance", Journal of Cardiovascular Magnetic Resonance 12 (2010), 57, sections "Central
Volume Principle" and "Deconvolution Analysis", Eqs. (3) and (4),
https://doi.org/10.1186/1532-429x-12-57. -/
public theorem_wanted central_volume_principle
    (F V : ℝ) (q cin cout RF h : ℝ → ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ]
    (hF : 0 < F)
    (hq0 : q 0 = 0)
    (hcin : ContinuousOn cin (Ici 0))
    (hcout : ContinuousOn cout (Ici 0))
    (hRF : ContinuousOn RF (Ici 0))
    (hfick : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt q (F * (cin t - cout t)) (Ici 0) t)
    (hconvolution : ∀ t ∈ Ici (0 : ℝ),
      q t = ∫ τ in 0..t, cin (t - τ) * RF τ)
    (hno_instant : μ (Iic 0) = 0)
    (hh_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ h t)
    (hh_cont : ContinuousOn h (Ioi 0))
    (hdensity : μ = (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (h t)))
    (hmean : Integrable (fun t : ℝ ↦ t) μ)
    (hstep_balance : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ ∫ τ in 0..s, RF τ)
        (F * (1 - cdf μ t)) (Ici 0) t)
    (hvolume : Tendsto (fun t ↦ ∫ τ in 0..t, RF τ) atTop (𝓝 V)) :
    let R := fun t ↦ RF t / RF 0
    let MTT := ∫ t, t ∂μ
    (∀ t ∈ Ici (0 : ℝ),
      q t = (∫ τ in 0..t, cin (t - τ) * RF τ) ∧
        q t = F * ∫ τ in 0..t, (cin τ - cout τ)) ∧
    RF 0 = F ∧
    (∀ t ∈ Ici (0 : ℝ), R t = μ.real (Ioi t)) ∧
    AntitoneOn R (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), 1 - R t = cdf μ t) ∧
    (∀ t ∈ Ioi (0 : ℝ), HasDerivAt R (-h t) t ∧ h t = -deriv R t) ∧
    μ = (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (-deriv R t)) ∧
    IntegrableOn R (Ioi 0) ∧
    IntegrableOn (fun t ↦ t * h t) (Ioi 0) ∧
    0 < MTT ∧
    MTT = (∫ t in Ioi (0 : ℝ), t * h t) ∧
    MTT = (∫ t in Ioi (0 : ℝ), R t) ∧
    V = F * MTT ∧
    F = V / MTT

end WantedExt.Biology.CentralVolumePrincipleWanted
