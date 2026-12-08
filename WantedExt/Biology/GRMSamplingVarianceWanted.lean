/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GREML
public import Domains.Biology.StatisticalGenetics.Relatedness
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

namespace WantedExt.Biology.GRMSamplingVarianceWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.StatisticalGenetics.Relatedness
open MathlibExt.Biology.StatisticalGenetics.GREML (grm)

/-- Sampling variance of genetic relationships at biallelic SNPs with known population
frequencies. There are `M > 0` SNPs and `N` individuals on one probability space.
Each `IBDModel` supplies measurable binary allele indicators and `0 < p < 1`.
Zero inbreeding gives the Hardy–Weinberg law `Binomial(2, p)` for each genotype;
the genotype counts of `j` and `k` are independent at each SNP.
The hypothesis `0 < M` excludes empty-SNP averages; `j ≠ k` is not assumed.

For `w = (x - 2p) / sqrt(2p(1-p))`, the off-diagonal product has mean `0` and
variance `1`. The naive diagonal `w^2` has mean `1` and variance
`(1 - 2p(1-p)) / (2p(1-p))`, tending to positive infinity at both frequency endpoints.
The GCTA diagonal `grmDiag`, equal to
`1 + (x^2 - (1 + 2p)x + 2p^2) / (2p(1-p))`, has mean `1` and variance `1`.
If genotype pairs at distinct SNPs are pairwise independent, averaging the
off-diagonal products or the GCTA diagonals gives variance `1/M`.

Source: J. Yang, B. Benyamin, B. P. McEvoy et al., "Common SNPs explain a large
proportion of the heritability for human height", Nature Genetics 42 (2010),
565–569, DOI 10.1038/ng.608, Online Methods, before equation [5] and equations
[5]–[6]. -/
public theorem_wanted relationship_sampling_variance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N M : ℕ) (hM : 0 < M) (D : Fin M → IBDModel μ (Fin N))
    (W : Ω → Matrix (Fin N) (Fin M) ℝ)
    (hW : ∀ ω i s, W ω i s =
      ((D s).genotype i ω - 2 * (D s).p) / √(2 * (D s).p * (1 - (D s).p)))
    (j k : Fin N)
    (hj : ∀ s, (D s).inbreeding j = 0) (hk : ∀ s, (D s).inbreeding k = 0)
    (hjk : ∀ s, (D s).genotype j ⟂ᵢ[μ] (D s).genotype k) :
    (∀ s : Fin M,
      (∫ ω, W ω j s * W ω k s ∂μ = 0 ∧
        Var[fun ω => W ω j s * W ω k s; μ] = 1) ∧
      (∫ ω, W ω j s ^ 2 ∂μ = 1 ∧
        Var[fun ω => W ω j s ^ 2; μ] =
          (1 - 2 * (D s).p * (1 - (D s).p)) / (2 * (D s).p * (1 - (D s).p))) ∧
      (∫ ω, (D s).grmDiag j ω ∂μ = 1 ∧ Var[(D s).grmDiag j; μ] = 1)) ∧
    (Tendsto (fun p : ℝ => (1 - 2 * p * (1 - p)) / (2 * p * (1 - p)))
        (𝓝[>] 0) atTop ∧
      Tendsto (fun p : ℝ => (1 - 2 * p * (1 - p)) / (2 * p * (1 - p)))
        (𝓝[<] 1) atTop) ∧
    ((Pairwise fun s t : Fin M =>
        (fun ω => ((D s).genotype j ω, (D s).genotype k ω)) ⟂ᵢ[μ]
          (fun ω => ((D t).genotype j ω, (D t).genotype k ω))) →
      Var[fun ω => grm (W ω) j k; μ] = 1 / (M : ℝ) ∧
      Var[fun ω => (∑ s : Fin M, (D s).grmDiag j ω) / (M : ℝ); μ] =
        1 / (M : ℝ))

end WantedExt.Biology.GRMSamplingVarianceWanted
