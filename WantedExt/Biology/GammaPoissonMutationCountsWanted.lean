/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.NegativeBinomial
public import MathlibExt.Probability.Distributions.GammaMoments
public import Mathlib.Probability.HasLaw

@[expose] public section

namespace WantedExt.Biology.GammaPoissonMutationCountsWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- The regional mutation-count null measure, with predicted mean rate `μ`, rate variance `v`,
cohort scaling `C`, and candidate probability mass `q`. For `μ, v, C > 0` and `q ≥ 0`,
its negative-binomial shape is `μ ^ 2 / v` and success probability is
`1 / (1 + C * (v / μ) * q)`. At `q = 0` it is the point mass at zero. -/
noncomputable def regionalMutationNull (μ v C q : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ =>
    ENNReal.ofReal (negBinomialPMF (μ ^ 2 / v) (1 / (1 + C * (v / μ) * q)) k) •
      Measure.dirac k

/-- **Gamma–Poisson model of regional mutation counts.** Each index `r : Fin n` labels a
distinct genomic region, and `ι` indexes its possible position/context/base-change SNVs.
The nonnegative probabilities `p r` sum to one over all possible SNVs in that region;
`I r` is a finite candidate set, and `M r i` is its observed count. The uncertain neutral
regional rate is Gamma with shape `α = μ ^ 2 / v` and scale `θ = v / μ`, where `μ > 0`
and `v = σ² > 0`. Mathlib uses rate, so `hgamma` specifies `gammaMeasure α (1 / θ)`.
The positive factor `C` scales the study cohort relative to the training cohort.

`hpoisson` specifies the marginal Poisson mixture obtained by thinning the regional rate
by `C * ∑ i ∈ I r, p r i`. The total candidate count has negative-binomial law with shape
`α` and success probability `1 / (1 + C * θ * ∑ i ∈ I r, p r i)`.
Its enrichment p-value at an observed count `m` is the inclusive upper tail `P(N ≥ m)`.
An unusually large count, hence a small upper-tail p-value, is statistical evidence of
positive selection under this null model.

For a finite union of distinct regions, `hregions` supplies independence of their total
counts. The union law is their convolution, represented by the sum map of the product
of the regional null measures; its p-value is the inclusive upper tail of this law.
The regions may have different success probabilities. Finite candidate sets and measurable
counts make the sums well-defined. Empty candidate sets, zero candidate probability mass,
and the empty union are included.

Source: M. A. Sherman, A. U. Yaari, O. Priebe, F. Dietlein, P.-R. Loh and B. Berger,
"Genome-wide mapping of somatic mutation rates uncovers drivers of cancer",
Nature Biotechnology 40 (2022), 1634–1643, Methods,
"Modeling mutation counts over an arbitrary set of positions",
https://doi.org/10.1038/s41587-022-01353-8. -/
theorem_wanted gamma_poisson_mutation_counts {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (n : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (μ v : Fin n → ℝ) (C : ℝ)
    (hμ : ∀ r, 0 < μ r) (hv : ∀ r, 0 < v r) (hC : 0 < C)
    (p : Fin n → ι → ℝ) (hp : ∀ r i, 0 ≤ p r i) (hnorm : ∀ r, ∑ i, p r i = 1)
    (I : Fin n → Finset ι) (M : Fin n → ι → Ω → ℕ)
    (hM : ∀ r i, Measurable (M r i)) (Λ : Fin n → Ω → ℝ)
    (hgamma : ∀ r, HasLaw (Λ r) (gammaMeasure (μ r ^ 2 / v r) (1 / (v r / μ r))) P)
    (hpoisson : ∀ r k,
      P.real {ω | (∑ i ∈ I r, M r i ω) = k} =
        poissonMixtureReal ((P.map (Λ r)).map
          (fun x => C * (∑ i ∈ I r, p r i) * x)) k)
    (hregions : iIndepFun (fun r ω => ∑ i ∈ I r, M r i ω) P) :
    let N : Fin n → Ω → ℕ := fun r ω => ∑ i ∈ I r, M r i ω
    let ν : Fin n → Measure ℕ := fun r =>
      regionalMutationNull (μ r) (v r) C (∑ i ∈ I r, p r i)
    let νUnion : Measure ℕ :=
      (Measure.pi ν).map (fun counts : Fin n → ℕ => ∑ r, counts r)
    (∀ r, HasLaw (N r) (ν r) P) ∧
    (∀ r m, P {ω | m ≤ N r ω} =
      ∑' k : ℕ, if m ≤ k then
        ENNReal.ofReal (negBinomialPMF (μ r ^ 2 / v r)
          (1 / (1 + C * (v r / μ r) * ∑ i ∈ I r, p r i)) k) else 0) ∧
    HasLaw (fun ω => ∑ r, N r ω) νUnion P ∧
    (∀ m, P {ω | m ≤ ∑ r, N r ω} = νUnion (Set.Ici m))

end WantedExt.Biology.GammaPoissonMutationCountsWanted
