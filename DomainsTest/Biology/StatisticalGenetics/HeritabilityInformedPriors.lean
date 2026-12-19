/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.HeritabilityInformedPriors

/-! Tests for the heritability-informed priors: the residual variance, worked Bolt and BayesR
mixtures whose second moments are the expected heritability, the ridge-as-Bolt identity, and
the GCTA (constant-heritability) case. -/

namespace DomainsTest.Biology.StatisticalGenetics.HeritabilityInformedPriors

open Domains.Biology.StatisticalGenetics.HeritabilityInformedPriors

/-- Two SNPs with expected heritabilities `1/4` and `1/8`. -/
noncomputable def e : Fin 2 → ℝ := ![1 / 4, 1 / 8]

/-- The residual variance is `1 - (1/4 + 1/8) = 5/8`. -/
theorem residual : residualVariance e = 5 / 8 := by
  rw [residualVariance, Fin.sum_univ_two]
  norm_num [e]

/-- The Bolt prior at `p = 1/10`, `f² = 1/5` has second moment `e j` at each SNP. -/
theorem bolt_two (j : Fin 2) :
    mixtureSecondMoment (boltWeights (1 / 10)) (boltVariances (1 / 10) (1 / 5) e j) = e j :=
  bolt_secondMoment (by norm_num) (by norm_num) e j

/-- Its first component really is the heavier one here: variance `8 * e j` against
`(2/9) * e j`. -/
theorem bolt_components (j : Fin 2) :
    boltVariances (1 / 10) (1 / 5) e j 0 = 8 * e j ∧
      boltVariances (1 / 10) (1 / 5) e j 1 = 2 / 9 * e j := by
  constructor <;> · rw [boltVariances]; norm_num

/-- The BayesR prior with `π = (0.9, 0.05, 0.03, 0.02)` has second moment `e j`. -/
theorem bayesR_two (j : Fin 2) :
    mixtureSecondMoment (bayesRWeights ![9 / 10, 5 / 100, 3 / 100, 2 / 100])
        (bayesRVariances ![9 / 10, 5 / 100, 3 / 100, 2 / 100] e j) = e j := by
  refine bayesR_secondMoment ?_ e j
  norm_num

/-- Those weights sum to one. -/
theorem bayesR_weights_sum :
    ∑ i, (![9 / 10, 5 / 100, 3 / 100, 2 / 100] : Fin 4 → ℝ) i = 1 := by
  rw [Fin.sum_univ_four]; norm_num

/-- The ridge prior is the Bolt prior at `p = f² = 1/2`. -/
theorem ridge_is_bolt_half (j : Fin 2) (i : Fin 2) :
    boltVariances (1 / 2) (1 / 2) e j i = e j := by
  rw [bolt_half_eq_ridge, ridge_secondMoment]

/-- Under the GCTA Model (constant `e`), the ridge variance does not depend on the SNP. -/
theorem gcta (v c : ℝ) (j l : Fin 2) :
    ridgeVariance v (fun _ => c) j = ridgeVariance v (fun _ => c) l := by
  rw [ridgeVariance_const, ridgeVariance_const]

/-- The Bolt prior, as main's `mixturePrior`, has second moment `e j` at each SNP. -/
theorem bolt_measure (j : Fin 2) (σ0 σ1 : NNReal)
    (h0 : (σ0 : ℝ) = boltVariances (1 / 10) (1 / 5) e j 0)
    (h1 : (σ1 : ℝ) = boltVariances (1 / 10) (1 / 5) e j 1) :
    ∫ x : ℝ, x ^ 2 ∂(MathlibExt.Biology.StatisticalGenetics.BOLTLMMVariational.mixturePrior
      (1 / 10) σ0 σ1) = e j :=
  boltPrior_variance (by norm_num) (by norm_num) e j (1 / 10) σ0 σ1 (by norm_num) h0 h1
    (by
      have : ((1 : NNReal) / 10) ≤ 1 := by
        rw [div_le_one (by norm_num)]; norm_num
      exact this)

/-- Relative shrinkage follows the expected heritabilities: here `2 : 1`. -/
theorem shrinkage_ratio (v : ℝ) :
    ridgeVariance v e 0 * e 1 = ridgeVariance v e 1 * e 0 :=
  relativeShrinkage v e 0 1

end DomainsTest.Biology.StatisticalGenetics.HeritabilityInformedPriors
