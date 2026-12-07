/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import MathlibExt.Probability.CdfContinuityPoints

open MeasureTheory ProbabilityTheory Set

namespace WantedExt.Chemistry

/-- **Exit-age distribution of a steady flow.** In a steady, conservative single-inlet,
single-outlet flow with eventual exit, `outletFlow` measures material elements by their
contribution to the outlet flow. Normalizing this finite, nonzero measure gives the sampling
probability `P`; it is not uniform sampling of the material inside the vessel. The measurable,
almost everywhere nonnegative, real-valued `T` records the elapsed time from entry to exit.
Thus eventual exit is represented by finite travel times, and its law `μ` is a probability
measure with CDF `F t = P.real {ω | T ω ≤ t}`.

An ordinary density `E` means that `μ` is Lebesgue measure on nonnegative times weighted by
`ENNReal.ofReal ∘ E`, with `E` nonnegative almost everywhere and integrable. Then
`F t = ∫ s in Icc 0 t, E s` for `t ≥ 0`, and `∫ s in Ici 0, E s = 1`. A fixed transit time
`τ ≥ 0` gives `Measure.dirac τ`, whose CDF includes a unit jump at `τ`, and has no ordinary
Lebesgue density. The atom is the CDF jump, as in
`MathlibExt.Probability.CdfContinuityPoints.measure_singleton_eq_cdf_sub_leftLim`.

For a conservative ideal pulse test, `q > 0` is the constant outlet volumetric flow and
`M > 0` is the injected tracer amount. Representative tracer transport and complete recovery
are expressed by `hresponse`: the measure of tracer amount passing the outlet, with density
`q * c`, equals `M • μ`. The response `c` is nonnegative almost everywhere, integrable, and has
positive integral. Its normalized representative `E t = c t / ∫ s in Ici 0, c s` represents
`μ`, integrates to one, and gives its CDF; complete recovery gives `q * ∫ s in Ici 0, c s = M`.
Density representatives are identified almost everywhere. Normalization uses total tracer
passing the outlet, rather than peak concentration.

Source: H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., Chapter 16,
§16.2.1 (pulse response) and §16.4.1 (ideal plug flow),
https://websites.umich.edu/~elements/5e/16chap/Fogler_Web_Ch16.pdf. -/
public theorem_wanted exitAgeDistribution_steadyFlow
    {Ω : Type*} [MeasurableSpace Ω]
    (outletFlow : Measure Ω) [IsFiniteMeasure outletFlow] [NeZero outletFlow]
    (T : Ω → ℝ) (hT : AEMeasurable T outletFlow)
    (hT_nonneg : ∀ᵐ ω ∂outletFlow, 0 ≤ T ω) :
    let P := (outletFlow univ)⁻¹ • outletFlow
    let μ := P.map T
    let F : ℝ → ℝ := cdf μ
    let ν : Measure ℝ := volume.restrict (Ici 0)
    IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧ HasLaw T μ P ∧
    (∀ t : ℝ, F t = P.real {ω | T ω ≤ t}) ∧ μ (Iio 0) = 0 ∧
    (∀ (E : ℝ → ℝ)
      (_hE_nonneg : ∀ᵐ t ∂ν, 0 ≤ E t)
      (_hE_int : Integrable E ν)
      (_hE_law : μ = ν.withDensity (fun t => ENNReal.ofReal (E t))),
      HasPDF T P volume ∧ (∫ t in Ici 0, E t) = 1 ∧
        ∀ t : ℝ, 0 ≤ t → F t = ∫ s in Icc 0 t, E s) ∧
    (∀ (τ : ℝ) (_hτ : 0 ≤ τ) (_hfixed : T =ᵐ[P] fun _ => τ),
      μ = Measure.dirac τ ∧ ¬ HasPDF T P volume ∧
        (∀ t : ℝ, F t = if t < τ then 0 else 1) ∧
        ENNReal.ofReal (F τ - Function.leftLim F τ) = 1) ∧
    ∀ (c : ℝ → ℝ) (q M : ℝ) (_hq : 0 < q) (_hM : 0 < M)
      (_hc_nonneg : ∀ᵐ t ∂ν, 0 ≤ c t)
      (_hc_int : Integrable c ν)
      (_hc_pos : 0 < ∫ t in Ici 0, c t)
      (_hresponse : ν.withDensity (fun t => ENNReal.ofReal (q * c t)) =
        ENNReal.ofReal M • μ),
      let E : ℝ → ℝ := fun t => c t / ∫ s in Ici 0, c s
      q * (∫ t in Ici 0, c t) = M ∧
      μ = ν.withDensity (fun t => ENNReal.ofReal (E t)) ∧
      HasPDF T P volume ∧ (∀ᵐ t ∂ν, 0 ≤ E t) ∧ Integrable E ν ∧
      (∫ t in Ici 0, E t) = 1 ∧
      (∀ t : ℝ, 0 ≤ t → F t = ∫ s in Icc 0 t, E s) ∧
      pdf T P ν =ᵐ[ν] fun t => ENNReal.ofReal (E t)

end WantedExt.Chemistry
