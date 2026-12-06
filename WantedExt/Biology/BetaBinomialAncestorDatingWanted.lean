/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.BetaBinomialAncestorDating
public import Mathlib.Probability.CDF

/-!
# Beta-binomial dating of a last common ancestor cell

The dating model and its refinements, using the proved posterior laws from
`Domains.Biology.CancerGenomics.BetaBinomialAncestorDating`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
open Domains.Biology.CancerGenomics.BetaBinomialAncestorDating

namespace WantedExt.Biology.BetaBinomialAncestorDatingWanted

/-- The Beta quantile on its closed support: the least `x ∈ [0, 1]` whose cumulative
probability is at least `p`. For positive shapes and `p ∈ [0, 1]`, the endpoint quantiles
are `0` and `1`. -/
noncomputable def betaQuantile (α β p : ℝ) : ℝ :=
  sInf {x : ℝ | x ∈ Icc 0 1 ∧ p ≤ cdf (betaMeasure α β) x}

/-- A credible region of mass `γ` whose density inside dominates the density outside,
up to Lebesgue null sets. This permits nonunique regions when the density has a plateau. -/
def IsHighestDensityRegion (μ : Measure ℝ) (density : ℝ → ℝ) (γ : ℝ) (s : Set ℝ) : Prop :=
  MeasurableSet s ∧ μ s = ENNReal.ofReal γ ∧
    ∀ᵐ x ∂volume.restrict s, ∀ᵐ y ∂volume.restrict sᶜ, density y ≤ density x

/-- **Beta-binomial dating of the last common ancestor of two lesions.** Under a constant
mutation rate per unit time, the measurable, mutually independent mutation arrival times
are uniform on `[0, tk]`. Counting arrivals before `0 ≤ tj < tk` gives the binomial likelihood.
For `tk > 0`, a `Beta(a, b)` prior with positive shapes and `nj ≤ nk` gives posterior ratio
`Beta(a + nj, b + nk - nj)` and mean birth age `tk * (a + nj) / (a + b + nk)`.
Beta quantiles give credible intervals for the birth age and the elapsed time `tk - tj`.
Highest-density intervals use a freely chosen lower tail probability, rather than necessarily
equal tails; their existence here assumes both posterior shapes are at least one. This
unimodality condition holds for the source's `Beta(34, 1.6)` prior. Without it, a Beta
highest-density region can be disconnected, although quantile credible intervals still exist.
The displayed densities include the Jacobian `1 / tk` for the age and elapsed-time laws.

As the total count tends to infinity and the shared fraction tends to `f`, the age posterior
concentrates at `f * tk`, and its mean tends there. Sequential updating expresses `a` shared
and `b` private pseudo-mutations. For three linearly ordered lesions with nested counts,
the intermediate ratio posterior is computed first; the ancestor age law integrates its
conditional posterior over the intermediate age law. The chain model uses independent
Beta priors for the two ratios, as encoded by `chainAgePosterior`.

Sources: S. I. Labidi-Galy et al., “High grade serous ovarian carcinomas originate in the
fallopian tube”, Nature Communications 8 (2017), 1093, Results, “Evolutionary timeline of
ovarian cancer development”, and Methods, “Estimating an evolutionary timeline”,
https://doi.org/10.1038/s41467-017-00962-1; S. Jones et al., “Comparative lesion sequencing
provides insights into tumor evolution”, PNAS 105 (2008), 4283–4288,
https://doi.org/10.1073/pnas.0712345105. -/
public theorem_wanted ancestorDating {a b tk : ℝ} {nk nj : ℕ}
    (ha : 0 < a) (hb : 0 < b) (htk : 0 < tk) (hcounts : nj ≤ nk) :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (U : Fin nk → Ω → ℝ)
        (tj : ℝ) (htj : 0 ≤ tj) (hjk : tj < tk),
      (∀ i, Measurable (U i)) → iIndepFun U P →
      (∀ i, pdf.IsUniform (U i) (Icc 0 tk) P) →
      HasLaw (fun ω => {i | U i ω < tj}.ncard)
        (binomial nk ⟨tj / tk, div_nonneg htj htk.le, (div_le_one₀ htk).2 hjk.le⟩) P) ∧
    ratioPosterior a b nk nj = betaMeasure (a + nj) (b + nk - nj) ∧
    IsProbabilityMeasure (agePosterior tk a b nk nj) ∧
    Integrable id (agePosterior tk a b nk nj) ∧
    (∫ x, x ∂agePosterior tk a b nk nj) = tk * (a + nj) / (a + b + nk) ∧
    (∀ (p q : ℝ), 0 ≤ p → p ≤ q → q ≤ 1 →
      agePosterior tk a b nk nj
          (Icc (tk * betaQuantile (a + nj) (b + nk - nj) p)
            (tk * betaQuantile (a + nj) (b + nk - nj) q)) = ENNReal.ofReal (q - p) ∧
      agePosterior tk a b nk nj
          {x | tk - x ∈ Icc (tk * (1 - betaQuantile (a + nj) (b + nk - nj) q))
            (tk * (1 - betaQuantile (a + nj) (b + nk - nj) p))} =
        ENNReal.ofReal (q - p)) ∧
    (1 ≤ a + nj → 1 ≤ b + nk - nj → ∀ γ : ℝ, γ ∈ Ioo 0 1 →
      ∃ p ∈ Icc 0 (1 - γ),
        IsHighestDensityRegion (agePosterior tk a b nk nj)
          (fun x => betaPDFReal (a + nj) (b + nk - nj) (x / tk) / tk) γ
          (Icc (tk * betaQuantile (a + nj) (b + nk - nj) p)
            (tk * betaQuantile (a + nj) (b + nk - nj) (p + γ))) ∧
        IsHighestDensityRegion ((agePosterior tk a b nk nj).map (fun x => tk - x))
          (fun x => betaPDFReal (a + nj) (b + nk - nj) (1 - x / tk) / tk) γ
          (Icc (tk * (1 - betaQuantile (a + nj) (b + nk - nj) (p + γ)))
            (tk * (1 - betaQuantile (a + nj) (b + nk - nj) p)))) ∧
    (∀ (total shared : ℕ → ℕ) (f : ℝ), (∀ i, shared i ≤ total i) →
      Tendsto total atTop atTop →
      Tendsto (fun i => (shared i : ℝ) / total i) atTop (𝓝 f) →
      f ∈ Icc 0 1 ∧
      Tendsto (fun i => ∫ x, x ∂agePosterior tk a b (total i) (shared i))
        atTop (𝓝 (f * tk)) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i => agePosterior tk a b (total i) (shared i)
          {x | ε ≤ |x - f * tk|}) atTop (𝓝 0)) ∧
    (∀ (n m : ℕ), m ≤ n →
      ratioPosterior (a + nj) (b + nk - nj) n m =
        ratioPosterior a b (nk + n) (nj + m)) ∧
    (∀ (a₂ b₂ tl : ℝ) (nl : ℕ), 0 < a₂ → 0 < b₂ → 0 < tl → nk ≤ nl →
      ratioPosterior a₂ b₂ nl nk = betaMeasure (a₂ + nk) (b₂ + nl - nk) ∧
      (∀ t : ℝ, agePosterior t a b nk nj =
        (betaMeasure (a + nj) (b + nk - nj)).map (fun r => t * r)) ∧
      IsProbabilityMeasure (chainAgePosterior tl a b a₂ b₂ nj nk nl) ∧
      ∀ s : Set ℝ, MeasurableSet s →
        chainAgePosterior tl a b a₂ b₂ nj nk nl s =
          ∫⁻ t, agePosterior t a b nk nj s ∂agePosterior tl a₂ b₂ nl nk)

end WantedExt.Biology.BetaBinomialAncestorDatingWanted
