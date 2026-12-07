/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Quantile
public import Domains.Biology.CancerGenomics.BetaBinomialAncestorDating

/-!
# Beta-binomial dating of a last common ancestor cell

Quantile and highest-density intervals for the ancestor age, using the posterior laws from
`Domains.Biology.CancerGenomics.BetaBinomialAncestorDating`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open Domains.Biology.CancerGenomics.BetaBinomialAncestorDating

namespace WantedExt.Biology.BetaBinomialAncestorDatingWanted

/-- A highest-density region of mass `γ` for a law `μ` with density `density`: `density` is a
nonnegative Lebesgue density of `μ` (`μ = volume.withDensity (ofReal ∘ density)`), the set `s`
is measurable with `μ s = ENNReal.ofReal γ`, and the density inside `s` dominates the density
outside, up to Lebesgue null sets. -/
def IsHighestDensityRegion (μ : Measure ℝ) (density : ℝ → ℝ) (γ : ℝ) (s : Set ℝ) : Prop :=
  (∀ x, 0 ≤ density x) ∧ μ = volume.withDensity (fun x => ENNReal.ofReal (density x)) ∧
    MeasurableSet s ∧ μ s = ENNReal.ofReal γ ∧
    ∀ᵐ x ∂volume.restrict s, ∀ᵐ y ∂volume.restrict sᶜ, density y ≤ density x

/-- **Quantile credible intervals for the ancestor's birth age.** For positive prior shapes
`a, b`, counts `nj ≤ nk` and `tk > 0`, write `Q` for the quantile function `cdfQuantile` of the
posterior ratio law `Beta(a + nj, b + nk - nj)`. For levels `0 < p ≤ q < 1`, the posterior law
of the birth age gives `[tk Q(p), tk Q(q)]` mass `q - p`, and the posterior law of the elapsed
time `tk - tj` gives `[tk (1 - Q(q)), tk (1 - Q(p))]` mass `q - p`.

Sources: S. I. Labidi-Galy et al., “High grade serous ovarian carcinomas originate in the
fallopian tube”, Nature Communications 8 (2017), 1093, Results, “Evolutionary timeline of
ovarian cancer development”, and Methods, “Estimating an evolutionary timeline”,
https://doi.org/10.1038/s41467-017-00962-1, construct highest-posterior-density intervals from
this posterior; S. Jones et al., “Comparative lesion sequencing provides insights into tumor
evolution”, PNAS 105 (2008), 4283–4288, https://doi.org/10.1073/pnas.0712345105. The sources do
not prove the masses of quantile intervals. -/
public theorem_wanted agePosterior_cdfQuantile_Icc {a b tk : ℝ} {nk nj : ℕ}
    (ha : 0 < a) (hb : 0 < b) (htk : 0 < tk) (hcounts : nj ≤ nk)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    agePosterior tk a b nk nj
        (Icc (tk * cdfQuantile (betaMeasure (a + nj) (b + nk - nj)) p)
          (tk * cdfQuantile (betaMeasure (a + nj) (b + nk - nj)) q)) = ENNReal.ofReal (q - p) ∧
    agePosterior tk a b nk nj
        {x | tk - x ∈ Icc (tk * (1 - cdfQuantile (betaMeasure (a + nj) (b + nk - nj)) q))
          (tk * (1 - cdfQuantile (betaMeasure (a + nj) (b + nk - nj)) p))} =
      ENNReal.ofReal (q - p)

/-- **Highest-density intervals for the ancestor's birth age.** For positive prior shapes `a, b`,
counts `nj ≤ nk`, `tk > 0` and at least one posterior shape at least one
(`1 ≤ a + nj ∨ 1 ≤ b + nk - nj`), every mass `γ ∈ (0, 1)` has a
highest-density interval `[L, U] ⊆ [0, tk]` for the posterior law of the birth age, whose density
is `x ↦ betaPDFReal (a + nj) (b + nk - nj) (x / tk) / tk`, and one for the posterior law of the
elapsed time `tk - tj`, whose density is `x ↦ betaPDFReal (a + nj) (b + nk - nj) (1 - x / tk) / tk`.

Sources: S. I. Labidi-Galy et al., “High grade serous ovarian carcinomas originate in the
fallopian tube”, Nature Communications 8 (2017), 1093, Results, “Evolutionary timeline of
ovarian cancer development”, and Methods, “Estimating an evolutionary timeline”,
https://doi.org/10.1038/s41467-017-00962-1, construct 90% highest-posterior-density intervals
for the prior `Beta(34, 1.6)` and report 90% credible intervals for `tk - tj` under three other
priors; S. Jones et al., “Comparative lesion sequencing provides insights into tumor evolution”,
PNAS 105 (2008), 4283–4288, https://doi.org/10.1073/pnas.0712345105. The sources do not prove
that highest-density intervals exist, nor treat masses other than 90%. -/
public theorem_wanted exists_isHighestDensityRegion_agePosterior {a b tk : ℝ} {nk nj : ℕ}
    (ha : 0 < a) (hb : 0 < b) (htk : 0 < tk) (hcounts : nj ≤ nk)
    (hshape : 1 ≤ a + nj ∨ 1 ≤ b + nk - nj) {γ : ℝ} (hγ : γ ∈ Ioo 0 1) :
    (∃ L U : ℝ, 0 ≤ L ∧ L ≤ U ∧ U ≤ tk ∧
      IsHighestDensityRegion (agePosterior tk a b nk nj)
        (fun x => betaPDFReal (a + nj) (b + nk - nj) (x / tk) / tk) γ (Icc L U)) ∧
    (∃ L U : ℝ, 0 ≤ L ∧ L ≤ U ∧ U ≤ tk ∧
      IsHighestDensityRegion ((agePosterior tk a b nk nj).map (fun x => tk - x))
        (fun x => betaPDFReal (a + nj) (b + nk - nj) (1 - x / tk) / tk) γ (Icc L U))

end WantedExt.Biology.BetaBinomialAncestorDatingWanted
