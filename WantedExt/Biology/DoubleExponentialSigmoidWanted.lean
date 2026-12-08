/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Double-exponential sigmoid spike-to-fluorescence model -/

@[expose] public section

namespace WantedExt.Biology.DoubleExponentialSigmoidWanted

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- The single-spike response $h(s) = e^{-s/\tau_d}\,(1 - e^{-s/\tau_r})$ for rise and decay times
$\tau_r$ and $\tau_d$, evaluated at elapsed times $s \ge 0$. -/
noncomputable def spikeKernel (τr τd s : ℝ) : ℝ :=
  Real.exp (-s / τd) * (1 - Real.exp (-s / τr))

/-- The rectified calcium $c(t) = \max\bigl(0, \sum_{t_j < t} h(t - t_j) + n_i(t)\bigr)$, where
$h$ is `spikeKernel τr τd`, the $t_j$ are the spike times and $n_i$ is the internal noise. Indexed
spikes retain multiplicity; internal noise is added before rectification. -/
noncomputable def calcium {ι Ω : Type*} (spikeTime : ι → ℝ) (τr τd : ℝ)
    (internalNoise : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  max 0 ((∑' j : {j : ι // spikeTime j < t},
    spikeKernel τr τd (t - spikeTime j)) + internalNoise t ω)

/-- The fluorescence $F_m\,\sigma\bigl(k\,(c(t) - c_{1/2})\bigr) + n_e(t)$, where
$\sigma(x) = 1/(1 + e^{-x})$ is the logistic function, $c$ is the rectified calcium (`calcium`),
$F_m$ (`Fm`) is the amplitude, $k$ the steepness, $c_{1/2}$ (`cHalf`) the calcium level at which
the sigmoid term is $F_m/2$, and $n_e$ the external noise, added after the calcium
transformation. -/
noncomputable def fluorescence {ι Ω : Type*} (spikeTime : ι → ℝ)
    (τr τd Fm k cHalf : ℝ) (internalNoise externalNoise : ℝ → Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  Fm * Real.sigmoid (k * (calcium spikeTime τr τd internalNoise t ω - cHalf)) +
    externalNoise t ω

/-- The elapsed time $\tau_r \log(1 + \tau_d/\tau_r)$. For $\tau_r, \tau_d > 0$ this is where the
single-spike response peaks, as `doubleExponentialSigmoid_model` states. -/
noncomputable def peakTime (τr τd : ℝ) : ℝ :=
  τr * Real.log (1 + τd / τr)

/-- Unilateral Laplace transform of the single-spike response. -/
noncomputable def laplaceResponse (τr τd : ℝ) (ζ : ℂ) : ℂ :=
  ∫ s : ℝ in Set.Ici 0,
    Complex.exp (-ζ * (s : ℂ)) * (spikeKernel τr τd s : ℂ)

/-- The Hill fluorescence response $F_{\max}\,c^n/(c^n + K_d)$ at calcium level $c$; `n` is a real
Hill exponent. -/
noncomputable def hillResponse (Fmax n Kd c : ℝ) : ℝ :=
  Fmax * c ^ n / (c ^ n + Kd)

/-- The Hill fluorescence $F_{\max}\,c(t)^n/(c(t)^n + K_d) + n_e(t)$, with $c$ the rectified calcium
(`calcium`) and $n_e$ the external noise, as in the sigmoid model. -/
noncomputable def hillFluorescence {ι Ω : Type*} (spikeTime : ι → ℝ)
    (τr τd Fmax n Kd : ℝ) (internalNoise externalNoise : ℝ → Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  hillResponse Fmax n Kd (calcium spikeTime τr τd internalNoise t ω) + externalNoise t ω

/-- The double-exponential sigmoid spike-to-fluorescence forward model, with rise and decay times
`τr > 0` and `τd > 0`: sum the responses of strictly earlier indexed spikes, add internal Gaussian
noise, rectify at zero, apply the sigmoid, and add external Gaussian noise. Its single-spike
response peaks at `τr * log (1 + τd / τr)` and has the unilateral Laplace transform
`1 / (ζ + 1 / τd) - 1 / (ζ + 1 / τd + 1 / τr)`. Here low-pass means
that the magnitude at `ζ = ω * I` is nonincreasing for `ω ≥ 0` and tends to zero as `ω → ∞`.
The Hill alternative replaces the sigmoid response by `Fmax * c ^ n / (c ^ n + Kd)`.

Summability makes the spike sum convergent without restricting to finite trains; finite indexed
trains satisfy this condition automatically. The Laplace convergence domain is
`ζ.re > -1 / τd`. These are mathematical well-definedness conditions for the displayed sums and
integrals. The noise assumptions specify only marginal laws, with nonnegative standard deviations
and possibly zero variance; they impose no independence or temporal covariance. Real powers are
used for the Hill exponent, on the nonnegative calcium values produced by rectification.

Source: Z. Wei, B. J. Lin, T. W. Chen, K. Daie, K. Svoboda, and S. Druckmann,
"A comparison of neuronal population dynamics measured with calcium imaging and
electrophysiology", PLoS Computational Biology 16:e1008198 (2020), Methods, spike-to-fluorescence
model, equations (1) and (2), https://doi.org/10.1371/journal.pcbi.1008198. -/
public theorem_wanted doubleExponentialSigmoid_model {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (spikeTime : ι → ℝ)
    (τr τd : ℝ) (hτr : 0 < τr) (hτd : 0 < τd)
    (Fm k cHalf Fmax n Kd : ℝ) (σi σe : ℝ≥0)
    (internalNoise externalNoise : ℝ → Ω → ℝ)
    (hInternal : ∀ t : ℝ, HasLaw (internalNoise t) (gaussianReal 0 (σi ^ 2)) P)
    (hExternal : ∀ t : ℝ, HasLaw (externalNoise t) (gaussianReal 0 (σe ^ 2)) P)
    (hSpikes : ∀ t : ℝ, Summable (fun j : {j : ι // spikeTime j < t} =>
      spikeKernel τr τd (t - spikeTime j))) :
    (∀ (t : ℝ) (ω : Ω), calcium spikeTime τr τd internalNoise t ω =
      max 0 ((∑' j : {j : ι // spikeTime j < t},
        Real.exp (-(t - spikeTime j) / τd) *
          (1 - Real.exp (-(t - spikeTime j) / τr))) + internalNoise t ω)) ∧
    (∀ (t : ℝ) (ω : Ω), fluorescence spikeTime τr τd Fm k cHalf
      internalNoise externalNoise t ω =
        Fm / (1 + Real.exp (-k *
          (calcium spikeTime τr τd internalNoise t ω - cHalf))) + externalNoise t ω) ∧
    (0 ≤ peakTime τr τd ∧ ∀ s : ℝ, 0 ≤ s →
      spikeKernel τr τd s ≤ spikeKernel τr τd (peakTime τr τd)) ∧
    (∀ ζ : ℂ, -1 / τd < ζ.re →
      IntegrableOn (fun s : ℝ =>
        Complex.exp (-ζ * (s : ℂ)) * (spikeKernel τr τd s : ℂ)) (Set.Ici 0) ∧
      laplaceResponse τr τd ζ =
        1 / (ζ + 1 / (τd : ℂ)) - 1 / (ζ + 1 / (τd : ℂ) + 1 / (τr : ℂ))) ∧
    (AntitoneOn (fun ω : ℝ => ‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖)
      (Set.Ici 0) ∧
      Tendsto (fun ω : ℝ => ‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖)
        atTop (nhds 0)) ∧
    (∀ (t : ℝ) (ω : Ω), hillFluorescence spikeTime τr τd Fmax n Kd
      internalNoise externalNoise t ω =
        Fmax * (calcium spikeTime τr τd internalNoise t ω) ^ n /
          ((calcium spikeTime τr τd internalNoise t ω) ^ n + Kd) + externalNoise t ω)

end WantedExt.Biology.DoubleExponentialSigmoidWanted
