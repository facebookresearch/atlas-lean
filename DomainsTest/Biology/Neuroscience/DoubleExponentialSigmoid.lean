/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.DoubleExponentialSigmoid

/-!
# Tests of the double-exponential sigmoid spike-to-fluorescence model

Instantiates `doubleExponentialSigmoid_model` at rise time `τr = 1`, decay time `τd = 2`, and a
two-spike train, checking each of its six conclusions on non-degenerate values.
-/

set_option linter.privateModule false

namespace DomainsTest.Biology.DoubleExponentialSigmoid

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.DoubleExponentialSigmoidWanted
open scoped NNReal Topology

/-- Calcium unfolding on the two-spike train at time `t = 2`. -/
theorem calcium_two_spikes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (σi σe : ℝ≥0) (internalNoise externalNoise : ℝ → Ω → ℝ)
    (hInternal : ∀ t : ℝ, HasLaw (internalNoise t) (gaussianReal 0 (σi ^ 2)) P)
    (hExternal : ∀ t : ℝ, HasLaw (externalNoise t) (gaussianReal 0 (σe ^ 2)) P)
    (ω : Ω) :
    calcium (fun j : Fin 2 => (j.val : ℝ)) 1 2 internalNoise 2 ω =
      max 0 ((∑' j : {j : Fin 2 // (j.val : ℝ) < 2},
        Real.exp (-(2 - (j.val : ℝ)) / 2) * (1 - Real.exp (-(2 - (j.val : ℝ)) / 1))) +
        internalNoise 2 ω) :=
  (doubleExponentialSigmoid_model P (fun j : Fin 2 => (j.val : ℝ)) 1 2 one_pos two_pos
    1 1 0 1 2 1 σi σe internalNoise externalNoise hInternal hExternal
    (fun _ => Summable.of_finite)).1 2 ω

/-- Fluorescence unfolding on the two-spike train at time `t = 2`. -/
theorem fluorescence_two_spikes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (σi σe : ℝ≥0) (internalNoise externalNoise : ℝ → Ω → ℝ)
    (hInternal : ∀ t : ℝ, HasLaw (internalNoise t) (gaussianReal 0 (σi ^ 2)) P)
    (hExternal : ∀ t : ℝ, HasLaw (externalNoise t) (gaussianReal 0 (σe ^ 2)) P)
    (ω : Ω) :
    fluorescence (fun j : Fin 2 => (j.val : ℝ)) 1 2 1 1 0 internalNoise externalNoise 2 ω =
      1 / (1 + Real.exp (-1 *
        (calcium (fun j : Fin 2 => (j.val : ℝ)) 1 2 internalNoise 2 ω - 0))) +
        externalNoise 2 ω :=
  (doubleExponentialSigmoid_model P (fun j : Fin 2 => (j.val : ℝ)) 1 2 one_pos two_pos
    1 1 0 1 2 1 σi σe internalNoise externalNoise hInternal hExternal
    (fun _ => Summable.of_finite)).2.1 2 ω

/-- The peak time `peakTime 1 2 = log 3` is nonnegative, and the kernel value at it is
at least the values at `s = 1 / 2` and `s = 2`, which lie on each side of the peak time. -/
theorem peak_one_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (σi σe : ℝ≥0) (internalNoise externalNoise : ℝ → Ω → ℝ)
    (hInternal : ∀ t : ℝ, HasLaw (internalNoise t) (gaussianReal 0 (σi ^ 2)) P)
    (hExternal : ∀ t : ℝ, HasLaw (externalNoise t) (gaussianReal 0 (σe ^ 2)) P) :
    0 ≤ peakTime 1 2 ∧
    spikeKernel 1 2 (1 / 2) ≤ spikeKernel 1 2 (peakTime 1 2) ∧
    spikeKernel 1 2 2 ≤ spikeKernel 1 2 (peakTime 1 2) := by
  have hpeak := (doubleExponentialSigmoid_model P (fun j : Fin 2 => (j.val : ℝ)) 1 2
    one_pos two_pos 1 1 0 1 2 1 σi σe internalNoise externalNoise hInternal hExternal
    (fun _ => Summable.of_finite)).2.2.1
  refine ⟨hpeak.1, hpeak.2 (1 / 2) (by norm_num), hpeak.2 2 (by norm_num)⟩

/-- Laplace integrability and value at `ζ = 1`. -/
theorem laplaceResponse_one_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (σi σe : ℝ≥0) (internalNoise externalNoise : ℝ → Ω → ℝ)
    (hInternal : ∀ t : ℝ, HasLaw (internalNoise t) (gaussianReal 0 (σi ^ 2)) P)
    (hExternal : ∀ t : ℝ, HasLaw (externalNoise t) (gaussianReal 0 (σe ^ 2)) P) :
    IntegrableOn (fun s : ℝ => Complex.exp (-1 * (s : ℂ)) * (spikeKernel 1 2 s : ℂ))
      (Set.Ici 0) ∧
    laplaceResponse 1 2 1 =
      1 / (1 + 1 / ((2 : ℝ) : ℂ)) - 1 / (1 + 1 / ((2 : ℝ) : ℂ) + 1 / ((1 : ℝ) : ℂ)) :=
  (doubleExponentialSigmoid_model P (fun j : Fin 2 => (j.val : ℝ)) 1 2 one_pos two_pos
    1 1 0 1 2 1 σi σe internalNoise externalNoise hInternal hExternal
    (fun _ => Summable.of_finite)).2.2.2.1 1
    (by rw [Complex.one_re]; norm_num)

/-- Low-pass behavior: the magnitude at `ω = 2` is at most the magnitude at `ω = 1` and
tends to zero at infinity. -/
theorem lowpass_one_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (σi σe : ℝ≥0) (internalNoise externalNoise : ℝ → Ω → ℝ)
    (hInternal : ∀ t : ℝ, HasLaw (internalNoise t) (gaussianReal 0 (σi ^ 2)) P)
    (hExternal : ∀ t : ℝ, HasLaw (externalNoise t) (gaussianReal 0 (σe ^ 2)) P) :
    ‖laplaceResponse 1 2 (((2 : ℝ) : ℂ) * Complex.I)‖ ≤
      ‖laplaceResponse 1 2 (((1 : ℝ) : ℂ) * Complex.I)‖ ∧
    Tendsto (fun ω : ℝ => ‖laplaceResponse 1 2 ((ω : ℂ) * Complex.I)‖) atTop (nhds 0) := by
  have hlow := (doubleExponentialSigmoid_model P (fun j : Fin 2 => (j.val : ℝ)) 1 2
    one_pos two_pos 1 1 0 1 2 1 σi σe internalNoise externalNoise hInternal hExternal
    (fun _ => Summable.of_finite)).2.2.2.2.1
  refine ⟨?_, hlow.2⟩
  exact hlow.1 (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by norm_num)) (by norm_num)

/-- Hill fluorescence unfolding on the two-spike train at time `t = 2`. -/
theorem hill_two_spikes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (σi σe : ℝ≥0) (internalNoise externalNoise : ℝ → Ω → ℝ)
    (hInternal : ∀ t : ℝ, HasLaw (internalNoise t) (gaussianReal 0 (σi ^ 2)) P)
    (hExternal : ∀ t : ℝ, HasLaw (externalNoise t) (gaussianReal 0 (σe ^ 2)) P)
    (ω : Ω) :
    hillFluorescence (fun j : Fin 2 => (j.val : ℝ)) 1 2 1 2 1 internalNoise externalNoise 2 ω =
      1 * (calcium (fun j : Fin 2 => (j.val : ℝ)) 1 2 internalNoise 2 ω) ^ (2 : ℝ) /
        ((calcium (fun j : Fin 2 => (j.val : ℝ)) 1 2 internalNoise 2 ω) ^ (2 : ℝ) + 1) +
        externalNoise 2 ω :=
  (doubleExponentialSigmoid_model P (fun j : Fin 2 => (j.val : ℝ)) 1 2 one_pos two_pos
    1 1 0 1 2 1 σi σe internalNoise externalNoise hInternal hExternal
    (fun _ => Summable.of_finite)).2.2.2.2.2 2 ω

end DomainsTest.Biology.DoubleExponentialSigmoid
