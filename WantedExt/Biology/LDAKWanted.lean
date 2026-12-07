/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GREML
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# LD-weighted genetic relationship matrix (LDAK)

Diploid genotypes are centered at twice the allele frequency and scaled by the
Hardy–Weinberg standard deviation. SNP weights are supplied: the qualitative LD rule
down-weights redundant markers in high-LD regions and up-weights markers in low-LD regions.
It specifies no unique algorithm for computing these weights.
-/

@[expose] public section

namespace WantedExt.Biology.LDAKWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Allele-frequency-standardized diploid genotypes. This scaling does not assert
empirical column mean zero or empirical column variance one. -/
noncomputable def standardizedGenotypes {N M : ℕ}
    (x : Matrix (Fin N) (Fin M) ℝ) (p : Fin M → ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  fun i k => (x i k - 2 * p k) / Real.sqrt (2 * p k * (1 - p k))

/-- The joint Gaussian GREML phenotype law with fixed-effect design `D`, coefficients `β`,
and covariance `σgSq K + σeSq I`. The variance components are nonnegative.
Source: Evans et al. (2018), Online Methods, LDAK-SC and LDAK-MS. -/
def IsGREMLLaw {N C : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (D : Matrix (Fin N) (Fin C) ℝ) (β : Fin C → ℝ) (σgSq σeSq : ℝ≥0)
    (ν : Measure (Fin N → ℝ)) : Prop :=
  IsGaussian ν ∧
    (∀ i, ∫ y, y i ∂ν = (D.mulVec β) i) ∧
    ∀ i j, covariance (fun y => y i) (fun y => y j) ν =
      (σgSq : ℝ) * K i j + (σeSq : ℝ) * (1 : Matrix (Fin N) (Fin N) ℝ) i j

/-- Per-SNP effect variance for centered, unscaled genotypes, with total genetic variance
component `σgSq`: LD weighting times `[2p(1-p)]⁻¹`, the `α = -1` convention.
Used for frequencies in `(0, 1)` and nonnegative weights with positive total weight.
Sources: Speed et al. (2012); Evans et al. (2018). -/
noncomputable def effectVariance {M : ℕ} (p w : Fin M → ℝ) (σgSq : ℝ≥0)
    (k : Fin M) : ℝ :=
  (σgSq : ℝ) * w k / ((∑ l, w l) * (2 * p k * (1 - p k)))

/-- The LDAK genetic relationship matrix for diploid genotype counts in `{0, 1, 2}`,
allele frequencies in `(0, 1)`, and nonnegative SNP weights that are not all zero.
Its entries are weighted standardized genotype cross-products divided by total weight.
The frequency bounds make each SNP denominator positive, and the weight assumptions make
total weight positive, so no division by zero occurs. Unit weights recover `GREML.grm`
on `standardizedGenotypes`; no empirical standardization hypothesis is imposed.

For the returned matrix `K`, `IsGREMLLaw K D β σgSq σeSq ν` expresses the substitution
`y ∼ N(Dβ, σgSq K + σeSq I)`. The associated effect-variance scaling is `effectVariance`.
Local LD informs the supplied weights as described above; no inverse-LD-score formula
or universal monotonicity assertion is assumed.

Sources: D. Speed, G. Hemani, M. R. Johnson, D. J. Balding,
"Improved heritability estimation from genome-wide SNPs", AJHG 91 (2012), 1011–1021,
https://doi.org/10.1016/j.ajhg.2012.10.010;
L. M. Evans, R. Tahmasbi, S. I. Vrieze, et al., "Comparison of methods that use whole
genome data to estimate the heritability and genetic architecture of complex traits",
Nature Genetics 50 (2018), https://doi.org/10.1038/s41588-018-0108-x,
Online Methods, "Single- and multi-component LD-Adjusted Kinships (LDAK-SC and LDAK-MS)". -/
def_wanted ldakGRM {N M : ℕ} (x : Matrix (Fin N) (Fin M) ℝ) (p w : Fin M → ℝ)
    (hx : ∀ i k, x i k = 0 ∨ x i k = 1 ∨ x i k = 2)
    (hp : ∀ k, 0 < p k ∧ p k < 1) (hw : ∀ k, 0 ≤ w k) (hwne : ∃ k, w k ≠ 0) :
    {K : Matrix (Fin N) (Fin N) ℝ //
      (∀ i j, K i j =
        (∑ k, w k * ((x i k - 2 * p k) * (x j k - 2 * p k) /
          (2 * p k * (1 - p k)))) / (∑ k, w k)) ∧
      ((∀ k, w k = 1) →
        K = MathlibExt.Biology.StatisticalGenetics.GREML.grm (standardizedGenotypes x p))}

end WantedExt.Biology.LDAKWanted
