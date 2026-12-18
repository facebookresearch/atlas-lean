/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.GREML
public import Domains.Biology.PopulationGenetics.LogitLinearMixedModel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# LD-weighted genetic relationship matrix (LDAK)

Diploid genotypes are centered at twice the allele frequency and scaled by the
Hardy–Weinberg standard deviation. SNP weights are supplied: the qualitative LD rule
down-weights redundant markers in high-LD regions and up-weights markers in low-LD regions.
It specifies no unique algorithm for computing these weights.

The declarations keep the full names under which they were stated with the wanted definition
`ldakGRM`, so their pages stay linked.
-/

@[expose] public section

namespace WantedExt.Biology.LDAKWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **GREML phenotype law.** The joint Gaussian GREML phenotype law with fixed-effect design `D`,
coefficients `β`, and covariance $\sigma_g^2 K + \sigma_e^2 I$, for a relationship matrix `K` and
the identity $I$. The variance components $\sigma_g^2$ (`σgSq`) and $\sigma_e^2$ (`σeSq`) are
nonnegative.

Source: L. M. Evans, R. Tahmasbi, S. I. Vrieze, et al., "Comparison of methods that use whole
genome data to estimate the heritability and genetic architecture of complex traits",
Nature Genetics 50 (2018), https://doi.org/10.1038/s41588-018-0108-x, Online Methods,
"Single- and multi-component LD-Adjusted Kinships (LDAK-SC and LDAK-MS)". -/
def IsGREMLLaw {N C : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (D : Matrix (Fin N) (Fin C) ℝ) (β : Fin C → ℝ) (σgSq σeSq : ℝ≥0)
    (ν : Measure (Fin N → ℝ)) : Prop :=
  IsGaussian ν ∧
    (∀ i, ∫ y, y i ∂ν = (D.mulVec β) i) ∧
    ∀ i j, covariance (fun y => y i) (fun y => y j) ν =
      (σgSq : ℝ) * K i j + (σeSq : ℝ) * (1 : Matrix (Fin N) (Fin N) ℝ) i j

/-- **Per-SNP effect variance for centered, unscaled genotypes.** For SNP `k`, with allele frequency
$p_k$ and weight $w_k$, $\sigma_g^2 w_k / \bigl((\sum_l w_l) \cdot 2 p_k (1 - p_k)\bigr)$, the total
genetic variance component $\sigma_g^2$ (`σgSq`) times the normalized weight $w_k / \sum_l w_l$
times $[2 p_k (1 - p_k)]^{-1}$ (the $\alpha = -1$ convention). No hypothesis is imposed; with
$x / 0 = 0$ the value is $0$ when the total weight or $2 p_k (1 - p_k)$ is $0$. Used for frequencies
in $(0, 1)$ and nonnegative weights with positive total weight.

Source: D. Speed, G. Hemani, M. R. Johnson, D. J. Balding, "Improved heritability estimation
from genome-wide SNPs", AJHG 91 (2012), 1011–1021, https://doi.org/10.1016/j.ajhg.2012.10.010.

Source: L. M. Evans, R. Tahmasbi, S. I. Vrieze, et al., "Comparison of methods that use whole
genome data to estimate the heritability and genetic architecture of complex traits",
Nature Genetics 50 (2018), https://doi.org/10.1038/s41588-018-0108-x. -/
noncomputable def effectVariance {M : ℕ} (p w : Fin M → ℝ) (σgSq : ℝ≥0)
    (k : Fin M) : ℝ :=
  (σgSq : ℝ) * w k / ((∑ l, w l) * (2 * p k * (1 - p k)))

/-- The LDAK genetic relationship matrix for diploid genotype counts in `{0, 1, 2}`,
allele frequencies in `(0, 1)`, and nonnegative SNP weights that are not all zero.
Its entries are weighted standardized genotype cross-products divided by total weight.
The frequency bounds make each SNP denominator positive, and the weight assumptions make
total weight positive, so no division by zero occurs. Unit weights recover `GREML.grm`
on `Domains.Biology.PopulationGenetics.LogitLinearMixedModel.standardizedGenotype`; no
empirical standardization hypothesis is imposed.

For the returned matrix `K`, `IsGREMLLaw K D β σgSq σeSq ν` expresses the substitution
`y ∼ N(Dβ, σgSq K + σeSq I)`.
Local LD informs the supplied weights; no inverse-LD-score formula
or universal monotonicity assertion is assumed.

Sources: D. Speed, G. Hemani, M. R. Johnson, D. J. Balding,
"Improved heritability estimation from genome-wide SNPs", AJHG 91 (2012), 1011–1021,
https://doi.org/10.1016/j.ajhg.2012.10.010;
L. M. Evans, R. Tahmasbi, S. I. Vrieze, et al., "Comparison of methods that use whole
genome data to estimate the heritability and genetic architecture of complex traits",
Nature Genetics 50 (2018), https://doi.org/10.1038/s41588-018-0108-x,
Online Methods, "Single- and multi-component LD-Adjusted Kinships (LDAK-SC and LDAK-MS)". -/
@[nolint unusedArguments]
noncomputable def ldakGRM {N M : ℕ} (x : Matrix (Fin N) (Fin M) ℝ) (p w : Fin M → ℝ)
    (hx : ∀ i k, x i k = 0 ∨ x i k = 1 ∨ x i k = 2)
    (hp : ∀ k, 0 < p k ∧ p k < 1) (hw : ∀ k, 0 ≤ w k) (hwne : ∃ k, w k ≠ 0) :
    {K : Matrix (Fin N) (Fin N) ℝ //
      (∀ i j, K i j =
        (∑ k, w k * ((x i k - 2 * p k) * (x j k - 2 * p k) /
          (2 * p k * (1 - p k)))) / (∑ k, w k)) ∧
      ((∀ k, w k = 1) →
        K = MathlibExt.Biology.StatisticalGenetics.GREML.grm
          (Domains.Biology.PopulationGenetics.LogitLinearMixedModel.standardizedGenotype x p))} := by
  refine ⟨fun i j => (∑ k, w k * ((x i k - 2 * p k) * (x j k - 2 * p k) /
    (2 * p k * (1 - p k)))) / (∑ k, w k), fun _ _ => rfl, fun h1 => ?_⟩
  funext i j
  simp only [h1, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, MathlibExt.Biology.StatisticalGenetics.GREML.grm,
    Domains.Biology.PopulationGenetics.LogitLinearMixedModel.standardizedGenotype]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : 0 ≤ 2 * p k * (1 - p k) :=
    mul_nonneg (mul_nonneg zero_le_two (hp k).1.le) (sub_nonneg.2 (hp k).2.le)
  rw [div_mul_div_comm, Real.mul_self_sqrt hc]

end WantedExt.Biology.LDAKWanted
