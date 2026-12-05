/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FisherDecomposition
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Expected additive fraction at a locus with dominance -/

@[expose] public section

namespace WantedExt.Biology.ExpectedAdditiveFractionWanted

open Filter MeasureTheory
open MathlibExt.Biology.StatisticalGenetics.FisherDecomposition
open scoped Topology

/-- Expectation under the uniform allele-frequency distribution on `[0, 1]`. -/
noncomputable def uniformExpectation (v : ℝ → ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, v p

/-- Lower allele-frequency cutoff for a population of `N` diploid individuals. -/
noncomputable def neutralCutoff (N : ℕ) : ℝ := 1 / (2 * (N : ℝ))

/-- Exact normalizer `K = log ((1 - ε) / ε)`, where `ε = 1 / (2N)`. -/
noncomputable def neutralNormalizer (N : ℕ) : ℝ :=
  Real.log ((1 - neutralCutoff N) / neutralCutoff N)

/-- Neutral density on `[ε, 1 - ε]`; this interval is nondegenerate when `1 < N`. -/
noncomputable def neutralDensity (N : ℕ) (p : ℝ) : ℝ :=
  1 / (2 * neutralNormalizer N * p * (1 - p))

/-- Expectation under the truncated neutral allele-frequency distribution, for `1 < N`. -/
noncomputable def neutralExpectation (N : ℕ) (v : ℝ → ℝ) : ℝ :=
  ∫ p in neutralCutoff N..(1 - neutralCutoff N), v p * neutralDensity N p

/-- Ratio of expected additive and total genetic variances for the same averaging operator. -/
noncomputable def expectedAdditiveFraction (E : (ℝ → ℝ) → ℝ) (a d : ℝ) : ℝ :=
  E (fun p => addVar (biallelicFreq p) (biallelicValue a d)) /
    E (fun p => genVar (biallelicFreq p) (biallelicValue a d))

/-- Additive fraction of the genetic variance at one allele frequency. -/
noncomputable def additiveFraction (a d p : ℝ) : ℝ :=
  addVar (biallelicFreq p) (biallelicValue a d) /
    genVar (biallelicFreq p) (biallelicValue a d)

/-- Expected additive fraction for a biallelic locus with genotypic values `a, d, -a` and
Hardy–Weinberg proportions. The uniform expectations are `a²/3 + d²/15` and `2d²/15`, giving
`η² = 1 - 2d²/(5a² + 3d²)`. The normalized neutral density is truncated at `ε = 1/(2N)`.
Its exact finite-cutoff expectations below imply the leading terms `(a² + d²/3)/K` and
`d²/(3K)` and limiting fraction `1 - d²/(3a² + 2d²)` as `N → ∞`, with `K ~ log(2N)`.
Here `η²` is the ratio of expectations, not the expectation of a pointwise ratio.

Nonzero variation (`0 < a² + d²`) is required for the ratio claims. Complete dominance
(`d = a`, hence `a ≠ 0`) gives fraction `2/3` at `p = 1/2`, uniform fraction `3/4`, neutral
limiting fraction `4/5`, and pointwise fraction tending to one as the dominant allele becomes
rare (`p → 0`). Pure overdominance (`a = 0`, hence `d ≠ 0`) gives pointwise fraction tending
to one at either endpoint. All frequency limits are taken from within `(0, 1)`.

Source: W. G. Hill, M. E. Goddard and P. M. Visscher, "Data and theory point to mainly additive
genetic variance for complex traits", PLoS Genetics 4 (2008), e1000008, Theory ("Single Locus
with Arbitrary Dominance") and Results, https://doi.org/10.1371/journal.pgen.1000008. -/
public theorem_wanted expectedAdditiveFraction_eq (a d : ℝ) (hvariation : 0 < a ^ 2 + d ^ 2) :
    uniformExpectation (fun p => addVar (biallelicFreq p) (biallelicValue a d)) =
      a ^ 2 / 3 + d ^ 2 / 15 ∧
    uniformExpectation (fun p => domVar (biallelicFreq p) (biallelicValue a d)) =
      2 * d ^ 2 / 15 ∧
    expectedAdditiveFraction uniformExpectation a d =
      1 - 2 * d ^ 2 / (5 * a ^ 2 + 3 * d ^ 2) ∧
    (∀ N : ℕ, 1 < N →
      (∀ p ∈ Set.Icc (neutralCutoff N) (1 - neutralCutoff N), 0 ≤ neutralDensity N p) ∧
      IntervalIntegrable (neutralDensity N) volume (neutralCutoff N) (1 - neutralCutoff N) ∧
      neutralExpectation N (fun _ => 1) = 1 ∧
      let L := 1 - 2 * neutralCutoff N
      neutralExpectation N (fun p => addVar (biallelicFreq p) (biallelicValue a d)) =
        (a ^ 2 * L + d ^ 2 * L ^ 3 / 3) / neutralNormalizer N ∧
      neutralExpectation N (fun p => domVar (biallelicFreq p) (biallelicValue a d)) =
        d ^ 2 * L * (3 - L ^ 2) / (6 * neutralNormalizer N)) ∧
    Tendsto (fun N : ℕ => neutralNormalizer N / Real.log (2 * (N : ℝ)))
      atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun N : ℕ => neutralNormalizer N *
      neutralExpectation N (fun p => addVar (biallelicFreq p) (biallelicValue a d)))
      atTop (𝓝 (a ^ 2 + d ^ 2 / 3)) ∧
    Tendsto (fun N : ℕ => neutralNormalizer N *
      neutralExpectation N (fun p => domVar (biallelicFreq p) (biallelicValue a d)))
      atTop (𝓝 (d ^ 2 / 3)) ∧
    Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) a d)
      atTop (𝓝 (1 - d ^ 2 / (3 * a ^ 2 + 2 * d ^ 2))) ∧
    (d = a →
      additiveFraction a d (1 / 2) = 2 / 3 ∧
      expectedAdditiveFraction uniformExpectation a d = 3 / 4 ∧
      Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) a d)
        atTop (𝓝 (4 / 5 : ℝ)) ∧
      Tendsto (additiveFraction a d) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1)) ∧
    (a = 0 →
      Tendsto (additiveFraction a d) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
      Tendsto (additiveFraction a d) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1))

end WantedExt.Biology.ExpectedAdditiveFractionWanted
