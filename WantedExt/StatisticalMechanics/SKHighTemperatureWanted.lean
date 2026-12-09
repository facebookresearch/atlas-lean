/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.StatisticalMechanics.SpinGlass.GaussianSKHeatBath
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # High-temperature SK heat-bath Poincaré and gap bounds -/

@[expose] public section

open Filter MeasureTheory
open MathlibExt.Probability
open MathlibExt.Probability.SherringtonKirkpatrick
open scoped BigOperators Topology

namespace WantedExt.StatisticalMechanics

/-- The finite zero-field SK Gibbs measure with inverse temperature absorbed into `W`. -/
noncomputable def skGibbsMeasure (n : ℕ) (hn : 0 < n)
    (W : {p : Fin n × Fin n // p.1 < p.2} → ℝ) : Measure (Fin n → Bool) :=
  (PMF.ofFintype (fun x => ENNReal.ofReal ((gaussianSKHeatBath n hn 1).gibbs W x)) (by
    simpa only [(gaussianSKHeatBath n hn 1).gibbs_sum W,
      ENNReal.ofReal_one] using
      (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (fun x _ => ((gaussianSKHeatBath n hn 1).gibbs_pos W x).le)).symm)).toMeasure

/-- The rate-one-per-site energy `∑ᵢ Eπ[(f - Eπ[f | Xⱼ, j ≠ i])²]`. -/
noncomputable def skHeatBathEnergy (n : ℕ) (hn : 0 < n)
    (W : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  let μ := skGibbsMeasure n hn W
  ∑ i : Fin n, ∫ x,
    (f x - condExp (MeasurableSpace.comap
      (fun x : Fin n → Bool => fun j : {j : Fin n // j ≠ i} => x j) ⊤) μ f x) ^ 2 ∂μ

/-- For every `0 < β < 1`, there is one constant `C > 0`, depending only on `β`, such that
with disorder probability tending to one every real observable satisfies
`Varπ(f) ≤ C ∑ᵢ Eπ[(f - Eπ[f | Xⱼ, j ≠ i])²]`. With disorder probability tending to one,
the discrete heat-bath gap is at least `1 / (C n)` with the same constant.

The disorder is the image of `gaussianSKHeatBath`'s independent centered variance-`1/n`
couplings under multiplication by `β`. By `gaussianSKHeatBath_disorder_map_mul`, these
are independent centered couplings of variance `β²/n`; the realized Gibbs model uses
inverse temperature `1`. The energy uses native conditional expectations and sums over
sites. `gaussianSKHeatBath_discreteGap_eq` identifies the discrete gap with the infimum,
over observables of strictly positive variance, of the average over sites of the
Gibbs-expected site conditional variances divided by `Varπ(f)`. Sizes are indexed by
`n + 1`, covering all positive sizes and the same limit at infinity.

Source: OpenAI, *A spectral gap throughout the high-temperature Sherrington–Kirkpatrick
phase*, and the accompanying formal statement and model:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKHighTemperature.lean#L11-L72
Scope: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/227.md -/
public theorem_wanted gaussianSKHeatBath_highTemperature (β : ℝ)
    (hβ_pos : 0 < β) (hβ_lt_one : β < 1) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun n : ℕ =>
        ((gaussianSKHeatBath (n + 1) (Nat.succ_pos n) 1).disorderLaw.map
          (fun J => β • J)) {W | ∀ f : (Fin (n + 1) → Bool) → ℝ,
            FiniteProbability.variance
              ((gaussianSKHeatBath (n + 1) (Nat.succ_pos n) 1).gibbs W) f ≤
                C * skHeatBathEnergy (n + 1) (Nat.succ_pos n) W f})
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ =>
        ((gaussianSKHeatBath (n + 1) (Nat.succ_pos n) 1).disorderLaw.map
          (fun J => β • J)) {W |
            1 / (C * (n + 1 : ℕ)) ≤
              (gaussianSKHeatBath (n + 1) (Nat.succ_pos n) 1).discreteGap W})
        atTop (𝓝 1)

end WantedExt.StatisticalMechanics
