/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.PoissonDNdS
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.HasLaw
public import MathlibExt.Probability.Distributions.ChiSquare

/-!
# Chi-square limit of the dN/dS likelihood ratio test

Wilks' theorem for the Poisson dN/dS model of `Domains.Biology.CancerGenomics.PoissonDNdS`:
under neutrality (`ω ≡ 1`), as the numbers of sites grow, the likelihood ratio statistic of the
test with one ratio for the truncating substitutions converges in distribution to the
chi-square law with `2` degrees of freedom, the number of free ratios (`ω_m` and `ω_n = ω_e`)
that the alternative adds to the neutral hypothesis. This is the calibration of the source's
test for selection with `2` degrees of freedom.

## References

* I. Martincorena, K. M. Raine, M. Gerstung et al., "Universal Patterns of Selection in Cancer
  and Somatic Tissues", Cell 171 (2017) 1029–1041.e21, <https://doi.org/10.1016/j.cell.2017.09.042>
  (PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection".
* S. S. Wilks, "The large-sample distribution of the likelihood ratio for testing composite
  hypotheses", Ann. Math. Statist. 9 (1938) 60–62.
-/

open MeasureTheory ProbabilityTheory Filter
open Domains.Biology.CancerGenomics.PoissonDNdS

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.PoissonDNdSWanted

/-- **Chi-square limit of the dN/dS likelihood ratio test with one truncating ratio** (Wilks'
theorem). Let every cell `(i, k)` have `L (i, k) > 0` sites, and for `m = 0, 1, 2, …` let the
counts follow the Poisson dN/dS model (`countLaw`) with `m L (i, k)` sites and a neutral
parameter `θ` (`ω_m = ω_n = ω_e = 1`, any `t > 0` and relative rates `r`). Let `Λ_m` be the
likelihood ratio statistic `2 (sup_{ω_n = ω_e} ℓ - sup_{ω ≡ 1} ℓ)` of the counts at the sites
`m L` (`lrtStatistic` of `neutral` against `truncating`, suprema over all parameters of each
hypothesis). Then, as `m → ∞`, `Λ_m` converges in distribution to the chi-square law with `2`
degrees of freedom (`chiSquareMeasure 2`).

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem_wanted tendstoInDistribution_lrtStatistic_neutral_truncating {ι : Type*} [Fintype ι]
    {i₀ : ι} (L : ι × Impact → ℕ) (hL : ∀ c, L c ≠ 0) {θ : Params ι i₀} (hθ : θ ∈ neutral)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (chiSquareMeasure 2) P') :
    TendstoInDistribution
      (fun (m : ℕ) (n : ι × Impact → ℕ) =>
        lrtStatistic (m • L) n (neutral (i₀ := i₀)) truncating)
      atTop Z (fun m => countLaw (m • L) θ) P'

end WantedExt.Biology.CancerGenomics.PoissonDNdSWanted
