/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FisherDecomposition
public import Domains.Biology.StatisticalGenetics.ExpectedAdditiveFraction

/-! # Additive-by-additive epistasis and allele frequency -/

@[expose] public section

namespace WantedExt.Biology.AdditiveByAdditiveEpistasisWanted

open Filter
open scoped BigOperators Topology
open MathlibExt.Biology.StatisticalGenetics.FisherDecomposition
open WantedExt.Biology.ExpectedAdditiveFractionWanted
  (uniformExpectation neutralExpectation neutralNormalizer)

/-- Frequencies of the four haplotypes in linkage equilibrium. Drawing two independently
gives Hardy–Weinberg proportions at both biallelic loci. -/
def haplotypeFreq (p q : ℝ) (i : Bool × Bool) : ℝ :=
  biallelicFreq p i.1 * biallelicFreq q i.2

/-- Genotypic value `a(1 + x_B x_C)`, with homozygote/heterozygote codes `1, 0, -1`.
The first coordinate is the allele at `B`, and the second is the allele at `C`. -/
def epistaticValue (a : ℝ) (i j : Bool × Bool) : ℝ :=
  a * (1 + biallelicValue 1 0 i.1 j.1 * biallelicValue 1 0 i.2 j.2)

/-- Marginal genotypic value at `B`, averaging the model over both alleles at `C`. -/
noncomputable def marginalB (a q : ℝ) (b b' : Bool) : ℝ :=
  ∑ c, ∑ c', biallelicFreq q c * biallelicFreq q c' *
    epistaticValue a (b, c) (b', c')

/-- Marginal genotypic value at `C`, averaging the model over both alleles at `B`. -/
noncomputable def marginalC (a p : ℝ) (c c' : Bool) : ℝ :=
  ∑ b, ∑ b', biallelicFreq p b * biallelicFreq p b' *
    epistaticValue a (b, c) (b', c')

/-- Sum of Fisher's additive variances of the model's two marginal genotypic values. -/
noncomputable def additiveVariance (a p q : ℝ) : ℝ :=
  addVar (biallelicFreq p) (marginalB a q) +
    addVar (biallelicFreq q) (marginalC a p)

/-- Interaction residual after removing the population mean and both centered marginals. -/
noncomputable def interactionValue (a p q : ℝ) (i j : Bool × Bool) : ℝ :=
  let M := meanValue (haplotypeFreq p q) (epistaticValue a)
  epistaticValue a i j - M - (marginalB a q i.1 j.1 - M) -
    (marginalC a p i.2 j.2 - M)

/-- Weighted mean square of the model's interaction residual. -/
noncomputable def interactionVariance (a p q : ℝ) : ℝ :=
  meanValue (haplotypeFreq p q) (fun i j => interactionValue a p q i j ^ 2)

/-- Total genetic variance of the two-locus genotypic value. -/
noncomputable def geneticVariance (a p q : ℝ) : ℝ :=
  genVar (haplotypeFreq p q) (epistaticValue a)

/-- The additive fraction V_A/V_G at allele frequencies p and q: the model's additive variance
divided by its total genetic variance, meaningful when V_G > 0. -/
noncomputable def additiveFraction (a p q : ℝ) : ℝ :=
  additiveVariance a p q / geneticVariance a p q

/-- Independent averaging of both allele frequencies using the same one-locus operator. -/
noncomputable def jointExpectation (E : (ℝ → ℝ) → ℝ) (v : ℝ → ℝ → ℝ) : ℝ :=
  E (fun p => E (fun q => v p q))

/-- Ratio of expected additive variance to expected total genetic variance. -/
noncomputable def expectedAdditiveFraction (E : (ℝ → ℝ) → ℝ) (a : ℝ) : ℝ :=
  jointExpectation E (additiveVariance a) / jointExpectation E (geneticVariance a)

/-- Two unlinked biallelic loci in linkage equilibrium and Hardy–Weinberg proportions,
with genotypic value `G = a(1 + x_B x_C)`. For `H_p = 2p(1-p)` and `H_q = 2q(1-q)`,
the mean is `2a[pq + (1-p)(1-q)]`, and the additive, additive-by-additive and total
variances are `a²(H_p + H_q - 4H_pH_q)`, `a²H_pH_q` and
`a²(H_p + H_q - 3H_pH_q)`. The additive variance uses the existing single-locus
Fisher decomposition for each marginal obtained by averaging `G` over the other locus.
The interaction variance is the weighted mean square of `G` after subtracting its mean
and both centered marginal values.

Nonzero `a` and positive heterozygosity at some locus ensure the pointwise fraction
is meaningful. At `p = q = 1/2` all variance is epistatic; the fraction tends to one
as either frequency approaches either fixation endpoint, with the other frequency fixed
in `[0, 1]`. Exact fractions at equal frequencies `0.1, 0.2, 0.3, 0.4` round to
`0.88, 0.69, 0.43, 0.14`. Independent uniform averaging gives expected additive and
interaction variances `2a²/9` and `a²/9`, and ratio of expectations `2/3`.

For the normalized neutral density truncated at `ε = 1/(2N)`, put
`K = log((1-ε)/ε)` and `t = 1 - 1/N`. The exact ratio is
`(2 - 4t/K)/(2 - 3t/K)`. The source's `(2 - 4/K)/(2 - 3/K)` drops the cutoff
correction: the difference is negligible even after multiplication by `K` as `N → ∞`.
Also `K ~ log(2N)` and the ratio tends to one. All fixation limits are from `(0, 1)`.
No unproved one-locus wanted proposition is assumed.

Source: W. G. Hill, M. E. Goddard and P. M. Visscher, "Data and theory point to mainly
additive genetic variance for complex traits", PLoS Genetics 4 (2008), e1000008,
Theory ("Additive × Additive Model") and Results ("Two Locus Additive × Additive Model"),
https://doi.org/10.1371/journal.pgen.1000008. -/
public theorem_wanted additiveByAdditiveEpistasis_eq (a : ℝ) (hvariation : a ≠ 0) :
    (∀ p q : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
      let Hp := 2 * p * (1 - p)
      let Hq := 2 * q * (1 - q)
      meanValue (haplotypeFreq p q) (epistaticValue a) =
        2 * a * (p * q + (1 - p) * (1 - q)) ∧
      additiveVariance a p q = a ^ 2 * (Hp + Hq - 4 * Hp * Hq) ∧
      interactionVariance a p q = a ^ 2 * Hp * Hq ∧
      geneticVariance a p q = a ^ 2 * (Hp + Hq - 3 * Hp * Hq) ∧
      geneticVariance a p q = additiveVariance a p q + interactionVariance a p q ∧
      (0 < Hp + Hq →
        0 < geneticVariance a p q ∧
        additiveFraction a p q = 1 - Hp * Hq / (Hp + Hq - 3 * Hp * Hq))) ∧
    (additiveFraction a (1 / 2) (1 / 2) = 0 ∧
      interactionVariance a (1 / 2) (1 / 2) = geneticVariance a (1 / 2) (1 / 2)) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun p => additiveFraction a p r) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
      Tendsto (fun p => additiveFraction a p r) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1) ∧
      Tendsto (fun q => additiveFraction a r q) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
      Tendsto (fun q => additiveFraction a r q) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1)) ∧
    additiveFraction a (1 / 10) (1 / 10) = 64 / 73 ∧
    additiveFraction a (1 / 5) (1 / 5) = 9 / 13 ∧
    additiveFraction a (3 / 10) (3 / 10) = 16 / 37 ∧
    additiveFraction a (2 / 5) (2 / 5) = 1 / 7 ∧
    jointExpectation uniformExpectation (additiveVariance a) = 2 * a ^ 2 / 9 ∧
    jointExpectation uniformExpectation (interactionVariance a) = a ^ 2 / 9 ∧
    jointExpectation uniformExpectation (geneticVariance a) = a ^ 2 / 3 ∧
    expectedAdditiveFraction uniformExpectation a = 2 / 3 ∧
    (∀ N : ℕ, 1 < N →
      let K := neutralNormalizer N
      let t := 1 - 1 / (N : ℝ)
      jointExpectation (neutralExpectation N) (additiveVariance a) =
        a ^ 2 * (2 * t / K - 4 * (t / K) ^ 2) ∧
      jointExpectation (neutralExpectation N) (interactionVariance a) =
        a ^ 2 * (t / K) ^ 2 ∧
      jointExpectation (neutralExpectation N) (geneticVariance a) =
        a ^ 2 * (2 * t / K - 3 * (t / K) ^ 2) ∧
      expectedAdditiveFraction (neutralExpectation N) a =
        (2 - 4 * t / K) / (2 - 3 * t / K)) ∧
    Tendsto (fun N : ℕ => neutralNormalizer N / Real.log (2 * (N : ℝ)))
      atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun N : ℕ => neutralNormalizer N *
      (expectedAdditiveFraction (neutralExpectation N) a -
        (2 - 4 / neutralNormalizer N) / (2 - 3 / neutralNormalizer N)))
      atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) a)
      atTop (𝓝 (1 : ℝ))

end WantedExt.Biology.AdditiveByAdditiveEpistasisWanted
