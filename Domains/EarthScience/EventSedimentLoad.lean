/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Event sediment load

The suspended-sediment load of one bounded runoff event at a fixed outlet: the time integral of
concentration times discharge over the event.
-/

namespace WantedExt.EarthScience

open MeasureTheory Set

/-- Specify the suspended-sediment load `M` in kilograms for one fixed outlet and one fixed
concentration measure during the bounded event `[a, b]`, where `a < b`:
`M = ∫ t in Icc a b, C t * Q t`.

Time is measured in seconds, discharge `Q` in cubic metres per second, and concentration `C`
in kilograms per cubic metre. Real-valued functions encode finiteness. Both functions are
Lebesgue measurable and pointwise nonnegative on the event; `Q` and `C * Q` are integrable
with respect to Lebesgue time measure restricted to `[a, b]`. Lebesgue measurability is
represented by `AEMeasurable` for that restricted measure.

Sources: *Effect of Urban Stormwater Road Runoff of Different Land Use Types on an Urban River
in Shenzhen, China*, Water 11 (2019), 2545, Section 2.3, equation (1),
https://doi.org/10.3390/w11122545 (the concentration-times-discharge integral in the numerator);
Smith, Spaetzel and Woodford, USGS Scientific Investigations Report 2023–5127,
https://doi.org/10.3133/sir20235127, “Analysis Methods” and “Event-Mean Concentrations and Loads”. -/
@[expose] public noncomputable def event_sediment_load (a b : ℝ) (_hab : a < b) (Q C : ℝ → ℝ)
    (_hQ_meas : AEMeasurable Q (volume.restrict (Icc a b)))
    (_hC_meas : AEMeasurable C (volume.restrict (Icc a b)))
    (_hQ_nonneg : ∀ t ∈ Icc a b, 0 ≤ Q t)
    (_hC_nonneg : ∀ t ∈ Icc a b, 0 ≤ C t)
    (_hQ_int : Integrable Q (volume.restrict (Icc a b)))
    (_hCQ_int : Integrable (fun t => C t * Q t) (volume.restrict (Icc a b))) :
    {M : ℝ // M = ∫ t in Icc a b, C t * Q t} :=
  ⟨∫ t in Icc a b, C t * Q t, rfl⟩

end WantedExt.EarthScience
