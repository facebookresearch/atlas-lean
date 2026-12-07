/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set

namespace WantedExt.Physics

/-- For resistance `R > 0` in ohms and shunt capacitance `C > 0` in farads, let `g f` be the
nonnegative, dimensionless output-to-input RMS voltage gain of the amplifier and filter downstream
of the shunt at frequency `f ≥ 0` in hertz. Assume this gain is measurable on nonnegative
frequencies and its RC-weighted squared gain has a finite integral, expressed by `IntegrableOn`.
The integrated squared voltage gain is the real number
`G = ∫ f in Ici 0, g f ^ 2 / (1 + (2 * Real.pi * f * R * C) ^ 2)` with Lebesgue measure.

The supplied gain excludes the shunt attenuation, which the denominator accounts for once.
Since `R * C` has units of time, `2 * Real.pi * f * R * C` is dimensionless and `G` has units of
hertz. Squaring the voltage gain gives four times the integrand for gain two compared with gain
one over the same band. Sampled calibration measurements are outside this definition.

Source: MIT Department of Physics, *Johnson Noise and Shot Noise*, §II.2, Eqs. (10) and (13),
pp. 4–5:
https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/26a060b7d4f0e546a3f9648bababf994_MIT8_13-14F16-S17exp43.pdf -/
public def_wanted rcWeightedIntegratedSquaredVoltageGain (R C : ℝ) (g : ℝ → ℝ)
    (hR : 0 < R) (hC : 0 < C)
    (hMeasurable : Measurable (fun f : Ici (0 : ℝ) => g f))
    (hNonneg : ∀ f ∈ Ici (0 : ℝ), 0 ≤ g f)
    (hFinite : IntegrableOn
      (fun f : ℝ => g f ^ 2 / (1 + (2 * Real.pi * f * R * C) ^ 2)) (Ici 0) volume) :
    {G : ℝ // G = ∫ f in Ici (0 : ℝ),
      g f ^ 2 / (1 + (2 * Real.pi * f * R * C) ^ 2) ∂volume}

end WantedExt.Physics
