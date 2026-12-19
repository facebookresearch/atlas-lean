/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.SplittingTreeFrequencySpectrum
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential

/-!
# Almost sure limit of the allelic frequency spectrum of a splitting tree

In a supercritical splitting tree with neutral Poissonian mutations, the population size and the
allelic frequency spectrum, normalised by `e^{-α t}`, converge almost surely and in `L²` to
multiples of the same exponentially distributed limit `ℰ`, so that the number of alleles carried
by `k` individuals per individual converges on survival to the constant `c_k`:

* `almostSure_limit`: the limits of `e^{-α t} N_t` and `e^{-α t} A(k, t)` (Theorems 2.4 and 2.5);
* `spectrum_ratio_tendsto`: `A(k, t) / N_t → c_k` almost surely on survival;
* `scale_asymptotics`: the asymptotics of the scale function `W` and of the clonal scale function
  `W_θ` in the three regimes `θ < α`, `θ > α`, `θ = α` (Lemma 2.2).

## Corrections of the source

* The preprint's display (2.13) of `c_k` has `W_θ(a)` instead of `W_θ(a)²`; the square is used,
  as in its expectation formula (2.11), its covariance (3.1) and Champagnat–Lambert.
* In the clonal supercritical case, Lemma 2.2 prints `W_θ(t) ∼ e^{(α - θ) t} / ψ_θ(α - θ)`, whose
  denominator is `0`; the constant is `1 / ψ_θ'(α - θ)`, with
  `ψ_θ'(α - θ) = (α - θ) ψ'(α) / α`.

## References

* B. Henry, *Approximation of the allelic frequency spectrum in general supercritical branching
  populations*, Stochastic Process. Appl. 132 (2021), 192–225,
  <https://doi.org/10.1016/j.spa.2020.10.008>; read as the preprint arXiv:1701.07281v1 (January
  2017), whose numbering is used: Section 2, Lemma 2.2, Theorems 2.4 and 2.5, and Eq. (2.13); the
  published text was not checked.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.SplittingTreeFrequencySpectrumWanted

open MeasureTheory ProbabilityTheory Filter Set Topology Asymptotics
open scoped ENNReal
open Domains.Biology.PopulationGenetics.SplittingTree
open Domains.Biology.PopulationGenetics.SplittingTreeFrequencySpectrum

/-- **Almost sure limit of the allelic frequency spectrum.** Consider the splitting tree with
neutral Poissonian mutations `measure PV hb hθ` (lifetime law `PV` on `(0, ∞]`, `PV {0} = 0`,
birth rate `b > 0`, mutation rate `θ > 0`), the lifespan measure `Λ = b PV` with Laplace exponent
`ψ` (`laplaceExponent`), the scale function `W` of `Λ` (`IsScaleFunction`) and its clonal scale
function `W_θ`. In the supercritical case, when the largest nonnegative root `α` of `ψ` is
positive, there is a random variable `ℰ` that is exponentially distributed with parameter `1` under
the law conditioned on non-extinction (`Survives`), such that, with `N_t = popSize ω t` the number
of individuals alive and `A(k, t) = derivedAlleleCount ω t k` the number of derived alleles carried
by exactly `k` of them (the clonal family excluded), under the law of the tree,

* `e^{-α t} N_t → ℰ / ψ'(α)` almost surely and in `L²` as `t → ∞`;
* for every `k ≥ 1`, `e^{-α t} A(k, t) → c_k ℰ / ψ'(α)` almost surely and in `L²`, with
  `c_k = spectrumConstant W θ k`.

Source: Henry (2021), Theorems 2.4 and 2.5 (the preprint prints `c_k` without the square on
`W_θ`, see the corrections above). -/
theorem_wanted almostSure_limit (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] (hPV : PV {0} = 0)
    {b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ) {W : ℝ → ℝ}
    (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {α : ℝ} (hα : 0 < α)
    (hαroot : IsGreatest {x | 0 ≤ x ∧ laplaceExponent (ENNReal.ofReal b • PV) x = 0} α) :
    ∃ ℰ : Sample → ℝ, Measurable ℰ ∧
      ((measure PV hb hθ)[|{ω | Survives ω}]).map ℰ = expMeasure 1 ∧
      (∀ᵐ ω ∂measure PV hb hθ, Tendsto (fun t : ℝ => Real.exp (-(α * t)) * (popSize ω t : ℝ))
        atTop (𝓝 (ℰ ω / deriv (laplaceExponent (ENNReal.ofReal b • PV)) α))) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun ω => Real.exp (-(α * t)) * (popSize ω t : ℝ) -
        ℰ ω / deriv (laplaceExponent (ENNReal.ofReal b • PV)) α) 2 (measure PV hb hθ))
        atTop (𝓝 0) ∧
      ∀ k : ℕ, 1 ≤ k →
        (∀ᵐ ω ∂measure PV hb hθ, Tendsto
          (fun t : ℝ => Real.exp (-(α * t)) * (derivedAlleleCount ω t k : ℝ)) atTop
          (𝓝 (spectrumConstant W θ k * ℰ ω /
            deriv (laplaceExponent (ENNReal.ofReal b • PV)) α))) ∧
        Tendsto (fun t : ℝ => eLpNorm (fun ω => Real.exp (-(α * t)) *
          (derivedAlleleCount ω t k : ℝ) - spectrumConstant W θ k * ℰ ω /
            deriv (laplaceExponent (ENNReal.ofReal b • PV)) α) 2 (measure PV hb hθ))
          atTop (𝓝 0)

/-- **The frequency spectrum per individual.** Under the hypotheses of `almostSure_limit`, for
every `k ≥ 1`, `A(k, t) / N_t → c_k` almost surely under the law conditioned on non-extinction.

Source: Henry (2021), Section 1, Approximation 2 (`A(k, t) ≈ c_k N_t`); derived here from
Theorems 2.4 and 2.5, with `ℰ > 0` almost surely under the law conditioned on non-extinction and
`ψ'(α) > 0`: the source does not prove the statement as written. -/
theorem_wanted spectrum_ratio_tendsto (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV]
    (hPV : PV {0} = 0) {b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ) {W : ℝ → ℝ}
    (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {α : ℝ} (hα : 0 < α)
    (hαroot : IsGreatest {x | 0 ≤ x ∧ laplaceExponent (ENNReal.ofReal b • PV) x = 0} α) (k : ℕ)
    (hk : 1 ≤ k) :
    ∀ᵐ ω ∂(measure PV hb hθ)[|{ω | Survives ω}], Tendsto
      (fun t : ℝ => (derivedAlleleCount ω t k : ℝ) / (popSize ω t : ℝ)) atTop
      (𝓝 (spectrumConstant W θ k))

/-- **Asymptotics of the scale functions.** Under the same hypotheses, there is `γ > 0` with
`e^{-α t} ψ'(α) W(t) - 1 = O(e^{-γ t})`, and for the clonal scale function `W_θ`:
if `θ < α`, `W_θ(t) ∼ α e^{(α - θ) t} / ((α - θ) ψ'(α))`; if `θ > α`,
`W_θ(t) = θ / ψ(θ) + O(e^{-(θ - α) t})`; if `θ = α`, `W_θ(t) ∼ θ t / ψ'(α)`.

Source: Henry (2021), Lemma 2.2 (with the constant `1 / ψ_θ'(α - θ)` in the clonal supercritical
case, see the corrections above). -/
theorem_wanted scale_asymptotics (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV]
    (hPV : PV {0} = 0) {b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ) {W : ℝ → ℝ}
    (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {α : ℝ} (hα : 0 < α)
    (hαroot : IsGreatest {x | 0 ≤ x ∧ laplaceExponent (ENNReal.ofReal b • PV) x = 0} α) :
    (∃ γ : ℝ, 0 < γ ∧ (fun t : ℝ => Real.exp (-(α * t)) *
        deriv (laplaceExponent (ENNReal.ofReal b • PV)) α * W t - 1) =O[atTop]
      fun t : ℝ => Real.exp (-(γ * t))) ∧
    (θ < α → clonalScale W θ ~[atTop] fun t : ℝ => α * Real.exp ((α - θ) * t) /
      ((α - θ) * deriv (laplaceExponent (ENNReal.ofReal b • PV)) α)) ∧
    (α < θ → (fun t : ℝ =>
        clonalScale W θ t - θ / laplaceExponent (ENNReal.ofReal b • PV) θ) =O[atTop]
      fun t : ℝ => Real.exp (-((θ - α) * t))) ∧
    (θ = α → clonalScale W θ ~[atTop] fun t : ℝ =>
      θ * t / deriv (laplaceExponent (ENNReal.ofReal b • PV)) α)

end WantedExt.Biology.PopulationGenetics.SplittingTreeFrequencySpectrumWanted
