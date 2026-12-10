/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.StratifiedLDScore
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.Variance
public import Domains.Biology.StatisticalGenetics.StratifiedLDScoreStandardizedEffect

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.StratifiedLDScoreStandardizedEffectWanted

open MeasureTheory
open MathlibExt.Biology.StatisticalGenetics

/-- **Stratified LD-score regression with a confounding term** (Gazal et al. 2017, Eq. (1)): if the
per-SNP effect variances are linear in the annotations, `σ²_j = ∑_c τ_c a_{jc}` for every SNP `j`,
the genotype matrix is standardized, `N ≠ 0`, and the noise variance is written `σ²_e = N b + 1`,
then for every SNP `j`, `𝔼[χ²_j] = N ∑_c τ_c ℓ(j, c) + N b + 1`, where
`ℓ(j, c) = ∑_k a_{kc} r_{jk}²` is the annotation LD score. -/
theorem integral_chiSq_of_confounding {N M : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} (D : StratifiedLDScore.Model μ N M)
    (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c)
    (X : Matrix (Fin N) (Fin M) ℝ) (hN : N ≠ 0) (hX : LDScore.IsStandardized X)
    (b : ℝ) (hb : D.sigmaE2 = N * b + 1) (j : Fin M) :
    ∫ ω, D.chiSq X j ω ∂μ =
      N * ∑ c, τ c * StratifiedLDScore.annotLDScore X a j c + N * b + 1 := by
  rw [D.integral_chiSq_of_annot X a τ hσ hN j hX, hb]
  ring

end WantedExt.Biology.StatisticalGenetics.StratifiedLDScoreStandardizedEffectWanted
