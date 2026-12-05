/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.IndependentGammaRatesWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The independent gamma rates (IGR) relaxed clock has positive branch durations `Δ e`,
base rate `c`, expected substitution lengths `ℓ e = c * Δ e`, and variance-increase
parameter `v > 0` (the source's σ²). Its effective lengths `B e` are mutually independent,
with gamma shape `ℓ e / v` and scale `v`. Mathlib uses shape and rate, hence the rate `1 / v`.
Each branch has mean `ℓ e` and variance `v * ℓ e`; its average rate
`c * B e ω / ℓ e` equals effective length divided by duration.

The total effective length of any finite nonempty path has gamma shape equal to its
total expected length divided by `v`, with the same scale `v`. Thus two independent
pieces sum to the undivided branch law, and all subdivisions with the same total
expected length give the same law. A path is represented by its finite set of distinct
branches; nonemptiness excludes the zero-length path, whose law is a point mass at zero.
`HasLaw` supplies almost-everywhere measurability of the effective lengths.

Source: F. Ronquist et al., "A total-evidence approach to dating with fossils, applied
to the early radiation of the Hymenoptera", Systematic Biology 61(6) (2012), 973–999,
Materials and Methods, "Outline of Analyses" and "Relaxed-Clock Prior Parameters"
(Figure 2), https://doi.org/10.1093/sysbio/sys058. -/
theorem_wanted independent_gamma_rates_laws {E Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Δ ℓ : E → ℝ) (B : E → Ω → ℝ)
    (c v : ℝ) (hΔ : ∀ e, 0 < Δ e) (hc : 0 < c) (hℓ : ∀ e, ℓ e = c * Δ e)
    (hv : 0 < v) (hindep : iIndepFun B P)
    (hlaw : ∀ e, HasLaw (B e) (gammaMeasure (ℓ e / v) (1 / v)) P) :
    (∀ e, (∫ ω, B e ω ∂P) = ℓ e ∧ variance (B e) P = v * ℓ e ∧
      ∀ ω, c * B e ω / ℓ e = B e ω / Δ e) ∧
    (∀ s : Finset E, s.Nonempty →
      HasLaw (fun ω => ∑ e ∈ s, B e ω)
        (gammaMeasure ((∑ e ∈ s, ℓ e) / v) (1 / v)) P)

end WantedExt.Biology.IndependentGammaRatesWanted
