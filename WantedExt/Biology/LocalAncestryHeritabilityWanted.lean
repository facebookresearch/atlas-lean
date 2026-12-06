/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GREMLREML
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Heritability explained by local ancestry in a two-way admixed population -/

@[expose] public section

namespace WantedExt.Biology.LocalAncestryHeritabilityWanted

open MeasureTheory ProbabilityTheory

/-- Diploid local ancestry: the number of maternal and paternal copies from population one.
The haplotype index `0` denotes maternal and `1` paternal ancestry. -/
def ancestryDosage {Ω : Type*} {N : ℕ} (A : Fin N → Fin 2 → Ω → Fin 2)
    (s : Fin N) (ω : Ω) : ℝ :=
  (A s 0 ω).val + (A s 1 ω).val

/-- Diploid genotype: each haplotype selects the allele draw of its ancestral population. -/
def genotypeDosage {Ω : Type*} {N : ℕ} (A : Fin N → Fin 2 → Ω → Fin 2)
    (Z : Fin N → Fin 2 → Fin 2 → Ω → Fin 2) (s : Fin N) (ω : Ω) : ℝ :=
  ∑ h : Fin 2, ((A s h ω).val * (Z s h 1 ω).val +
    (1 - (A s h ω).val) * (Z s h 0 ω).val)

/-- Genotype centered by its population mean and divided by its population standard deviation. -/
noncomputable def standardizedGenotype {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (g : Fin N → Ω → ℝ) (s : Fin N) (ω : Ω) : ℝ :=
  (g s ω - ∫ u, g s u ∂μ) / Real.sqrt (variance (g s) μ)

/-- The additive phenotype with fixed per-SNP coefficients and environmental noise. -/
noncomputable def phenotype {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (g : Fin N → Ω → ℝ) (β : Fin N → ℝ) (ε : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ s, β s * standardizedGenotype μ g s ω) + ε ω

/-- SNP heritability parameter of the standardized additive model. -/
def snpHeritability {N : ℕ} (β : Fin N → ℝ) : ℝ := ∑ s, β s ^ 2

/-- Heritability explained by the entire vector of local ancestry dosages, defined through
conditional expectation rather than a closed formula. -/
noncomputable def ancestryHeritability {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (γ : Fin N → Ω → ℝ) (y : Ω → ℝ) : ℝ :=
  variance (μ[y | MeasurableSpace.comap (fun ω s => γ s ω) inferInstance]) μ

/-- Causal-variant differentiation, weighted by each SNP's squared effect. Division is total
in Lean; when all effects vanish this expression is zero and the ratio interpretation is unused. -/
noncomputable def causalDifferentiation {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (g : Fin N → Ω → ℝ) (p : Fin N → Fin 2 → unitInterval)
    (β : Fin N → ℝ) : ℝ :=
  ∑ s, (β s ^ 2 / snpHeritability β) *
    (((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 / variance (g s) μ)

/-- Centered Gaussian working model for the plug-in procedure. The matrix contains local
ancestry dosages standardized using empirical ancestry means and variances; `GREML.grm`
builds its kinship matrix and `GREMLREML.gremlCov` supplies the variance-component covariance.
Global ancestry and principal components enter as fixed effects before this centered model. -/
noncomputable def ancestryMixedModel {n N : ℕ} (Γ : Matrix (Fin n) (Fin N) ℝ)
    (v : ℝ × ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0
    (MathlibExt.Biology.StatisticalGenetics.GREMLREML.gremlCov
      (MathlibExt.Biology.StatisticalGenetics.GREML.grm Γ) v)

/-- Local-ancestry variance-component ratio, interpreted for nonnegative variance components
with positive total variance. -/
noncomputable def ancestryVarianceRatio (v : ℝ × ℝ) : ℝ := v.1 / (v.1 + v.2)

/-- Plug-in SNP-heritability approximation, interpreted when the denominator is nonzero.
This estimator is not asserted to equal the population SNP heritability. -/
noncomputable def pluginHeritability (θ F : ℝ) (v : ℝ × ℝ) : ℝ :=
  ancestryVarianceRatio v / (2 * θ * (1 - θ) * F)

/-- **Heritability explained by local ancestry in a two-way admixed population.** At finitely
many biallelic SNPs, both ancestral allele frequencies lie in `(0, 1)`. The global ancestry
proportion `Θ` has mean `θ ∈ (0, 1)`. Conditional on `Θ`, the maternal and paternal ancestries
at each SNP are independent Bernoulli draws. The four ancestral allele draws at a SNP are
independent Bernoulli draws, independent of global ancestry and the full haplotype ancestry
vector. No independence of local ancestries at different SNPs is required by this model.

The genotype and ancestry means and the total-variance formulas hold for varying `Θ`;
genotype variance gains the matching term `2 Var(Θ) (p₁ - p₀)²`. If `Θ = θ` almost surely,
the stated ancestry and genotype variance formulas hold. For a variance-one additive phenotype
with environmental noise independent of the joint genotype and
ancestry vectors, uncorrelated local ancestry at distinct causal SNPs gives exactly
`hγ² = 2 θ (1 - θ) h² F_STC`. The conditional expectation uses the entire dosage vector.
Measurability and square-integrable noise express the usual probability-model requirements;
the latter also follows from finite phenotype variance since the finite genotype sum is bounded.

For varying global ancestry, `ancestryMixedModel`, `ancestryVarianceRatio`, and
`pluginHeritability` describe the empirical-variance plug-in procedure, with global ancestry and
principal components as fixed effects. No exact identity or approximation error bound for that
procedure is asserted.

Source: N. Zaitlen, B. Pasaniuc, S. Sankararaman et al., "Leveraging population admixture to
characterize the heritability of complex traits", Nature Genetics 46 (2014), Online Methods,
equations (1)–(15), https://doi.org/10.1038/ng.3139. Equation (4) in the source is an
approximation with empirically estimated local-ancestry variance. -/
public theorem_wanted ancestryHeritability_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
    (Θ : Ω → unitInterval) (θ : ℝ) (hΘ : Measurable Θ)
    (hθ : 0 < θ ∧ θ < 1) (hmean : (∫ ω, (Θ ω : ℝ) ∂μ) = θ)
    (p : Fin N → Fin 2 → unitInterval)
    (hp : ∀ s k, 0 < (p s k : ℝ) ∧ (p s k : ℝ) < 1)
    (A : Fin N → Fin 2 → Ω → Fin 2)
    (hA : ∀ s h, Measurable (A s h))
    (hancestryLaw : ∀ s, ∀ᵐ q ∂μ.map Θ,
      condDistrib (fun ω => (A s 0 ω, A s 1 ω)) Θ μ q =
        (bernoulliMeasure (1 : Fin 2) 0 q).prod (bernoulliMeasure (1 : Fin 2) 0 q))
    (Z : Fin N → Fin 2 → Fin 2 → Ω → Fin 2)
    (hZ : ∀ s h k, Measurable (Z s h k))
    (halleleLaw : ∀ s h k, HasLaw (Z s h k) (bernoulliMeasure (1 : Fin 2) 0 (p s k)) μ)
    (halleleIndep : ∀ s, iIndepFun (fun hk : Fin 2 × Fin 2 => Z s hk.1 hk.2) μ)
    (halleleAncestryIndep : ∀ s,
      IndepFun (fun ω (hk : Fin 2 × Fin 2) => Z s hk.1 hk.2 ω)
        (fun ω => (Θ ω, fun sh : Fin N × Fin 2 => A sh.1 sh.2 ω)) μ) :
    (∀ s,
      (∫ ω, genotypeDosage A Z s ω ∂μ) =
        2 * (θ * (p s 1 : ℝ) + (1 - θ) * (p s 0 : ℝ)) ∧
      (∫ ω, ancestryDosage A s ω ∂μ) = 2 * θ ∧
      variance (ancestryDosage A s) μ =
        2 * θ * (1 - θ) + 2 * variance (fun ω => (Θ ω : ℝ)) μ ∧
      variance (genotypeDosage A Z s) μ =
        2 * (θ * (1 - θ) * ((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 +
          θ * (p s 1 : ℝ) * (1 - (p s 1 : ℝ)) +
          (1 - θ) * (p s 0 : ℝ) * (1 - (p s 0 : ℝ))) +
          2 * variance (fun ω => (Θ ω : ℝ)) μ *
            ((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2) ∧
    ((∀ᵐ ω ∂μ, (Θ ω : ℝ) = θ) →
      (∀ s,
        variance (ancestryDosage A s) μ = 2 * θ * (1 - θ) ∧
        variance (genotypeDosage A Z s) μ =
          2 * (θ * (1 - θ) * ((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 +
            θ * (p s 1 : ℝ) * (1 - (p s 1 : ℝ)) +
            (1 - θ) * (p s 0 : ℝ) * (1 - (p s 0 : ℝ)))) ∧
      ∀ (β : Fin N → ℝ) (ε : Ω → ℝ), MemLp ε 2 μ →
        IndepFun ε
          (fun ω => (fun s => genotypeDosage A Z s ω, fun s => ancestryDosage A s ω)) μ →
        variance (phenotype μ (genotypeDosage A Z) β ε) μ = 1 →
        (∀ s t, s ≠ t → β s ≠ 0 → β t ≠ 0 →
          covariance (ancestryDosage A s) (ancestryDosage A t) μ = 0) →
        ancestryHeritability μ (ancestryDosage A)
            (phenotype μ (genotypeDosage A Z) β ε) =
          2 * θ * (1 - θ) * snpHeritability β *
            causalDifferentiation μ (genotypeDosage A Z) p β)

end WantedExt.Biology.LocalAncestryHeritabilityWanted
