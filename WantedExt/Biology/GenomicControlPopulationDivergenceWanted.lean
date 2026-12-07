/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.AssociationTests.CochranArmitage
public import Domains.Biology.StatisticalGenetics.RareVariantInference.GenomicControl
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Genomic control under case–control population divergence
-/

@[expose] public section

namespace WantedExt.Biology.GenomicControlPopulationDivergenceWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction
open MathlibExt.Biology.StatisticalGenetics.RareVariantInference.GenomicControl

/-- Real genotype counts for `n` diploid individuals in Hardy–Weinberg proportions at allele
frequency `q`: classes `0`, `1`, `2` have proportions `(1-q)²`, `2q(1-q)`, `q²`.
These are population-proportion tables, without an integer-count assertion. -/
def hweRow (n q : ℝ) : Fin 3 → ℝ :=
  ![n * (1 - q) ^ 2, n * 2 * q * (1 - q), n * q ^ 2]

/-- **Genomic-control inflation under case–control population divergence.** There are `N/2`
diploid cases and `N/2` diploid controls, hence `N` chromosomes per group. The table clauses
use Hardy–Weinberg proportions within each group. With fixed pooled frequency `p`, write
`p₁ = p + εd/2`, `p₂ = p - εd/2`. The limits of squared correlation and trend statistic divided
by `ε²` give their leading terms `r2 j d` and `ca j d`. These are limits of the existing
genotype-table statistics, rather than exact frequency formulas for finite tables.

For each neutral marker, `D j` is the Gaussian surrogate for the frequency difference, with
variance `p(1-p)(2F + 1/N + 1/N)`. Here `p` is a deterministic reference frequency, the value
held fixed in this approximation; the hypothesis does not assert an exact Gaussian law for
bounded empirical frequencies or use a random variance. The resulting leading association
statistics form a `CommonInflationModel` with `λ = 1 + NF`, have law `λχ²₁`, and become `χ²₁`
after division by `λ`. The standardized squared frequency difference `afd` and `ca` have
proportional laws for every measurable difference, without a neutral-null assumption.

The final clause makes the limitation of a common correction precise: if two marker statistics
have different laws, no positive factor can give both the same `χ²₁` law. This expresses the
obstruction for heterogeneous older-divergence effects; it does not derive heterogeneity from
divergence time. Exact removal of recent-drift inflation is conditional on the Gaussian model.

Sources: A. L. Price, A. Helgason, S. Palsson et al., "The impact of divergence time on the nature
of population structure: an example from Iceland", PLoS Genetics (2009), Materials and Methods,
"Relationship between the distributions of allele frequency differences and disease association
statistics", https://doi.org/10.1371/journal.pgen.1000505; B. Devlin and K. Roeder,
"Genomic control for association studies", Biometrics 55 (1999), 997–1004. -/
public theorem_wanted genomicControl_population_divergence
    {Ω ι : Type*} [MeasurableSpace Ω] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ) (hN : 0 < N) (hEven : Even N)
    (p : ι → ℝ) (hp0 : ∀ j, 0 < p j) (hp1 : ∀ j, p j < 1)
    (F : ℝ≥0) (D : ι → Ω → ℝ)
    (hD : ∀ j, HasLaw (D j)
      (gaussianReal 0 (Real.toNNReal
        (p j * (1 - p j) * (2 * (F : ℝ) + 1 / (N : ℝ) + 1 / (N : ℝ))))) P) :
    let r2 : ι → ℝ → ℝ := fun j d => d ^ 2 / (2 * p j * (1 - p j))
    let ca : ι → ℝ → ℝ := fun j d => (N : ℝ) * r2 j d
    let afd : ι → ℝ → ℝ := fun j d => d ^ 2 / (p j * (1 - p j))
    let lam : ℝ≥0 := 1 + (N : ℝ≥0) * F
    (∀ j (p1 p2 : ℝ), p1 ∈ Set.Icc 0 1 → p2 ∈ Set.Icc 0 1 →
      (p1 + p2) / 2 = p j →
      let r := hweRow ((N : ℝ) / 2) p1
      let s := hweRow ((N : ℝ) / 2) p2
      ArmitageTrend.total r s = N ∧
      ArmitageTrend.alleleFreq r s = p j ∧
      ArmitageTrend.trendStat r s = (N : ℝ) * ArmitageTrend.corrSq r s) ∧
    (∀ j (d : ℝ),
      Tendsto (fun ε : ℝ =>
        ArmitageTrend.corrSq
          (hweRow ((N : ℝ) / 2) (p j + ε * d / 2))
          (hweRow ((N : ℝ) / 2) (p j - ε * d / 2)) / ε ^ 2)
        (𝓝[≠] 0) (𝓝 (r2 j d)) ∧
      Tendsto (fun ε : ℝ =>
        ArmitageTrend.trendStat
          (hweRow ((N : ℝ) / 2) (p j + ε * d / 2))
          (hweRow ((N : ℝ) / 2) (p j - ε * d / 2)) / ε ^ 2)
        (𝓝[≠] 0) (𝓝 (ca j d))) ∧
    (∃ G : CommonInflationModel P ι,
      G.lam = lam ∧
      (∀ j ω, G.score j ω = Real.sqrt ((N : ℝ) / (2 * p j * (1 - p j))) * D j ω) ∧
      (∀ j ω, ca j (D j ω) = G.score j ω ^ 2) ∧
      (∀ j, HasLaw (fun ω => ca j (D j ω))
        ((chiSquareMeasure 1).map (fun x : ℝ => (lam : ℝ) * x)) P) ∧
      (∀ j, HasLaw (fun ω => ca j (D j ω) / (lam : ℝ)) (chiSquareMeasure 1) P)) ∧
    (∀ j (E : Ω → ℝ), AEMeasurable E P →
      P.map (fun ω => ca j (E ω)) =
        (P.map (fun ω => afd j (E ω))).map (fun x : ℝ => (N : ℝ) / 2 * x)) ∧
    (∀ (T : ι → Ω → ℝ), (∀ j, AEMeasurable (T j) P) →
      (∃ j k, P.map (T j) ≠ P.map (T k)) →
      ¬ ∃ a : ℝ, 0 < a ∧ ∀ j,
        HasLaw (fun ω => T j ω / a) (chiSquareMeasure 1) P)

end WantedExt.Biology.GenomicControlPopulationDivergenceWanted
