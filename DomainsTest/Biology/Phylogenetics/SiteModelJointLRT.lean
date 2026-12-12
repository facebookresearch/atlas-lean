/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SiteModelJointLRT
import Mathlib.Tactic.NormNum

/-!
# Tests for the site-model likelihood ratio tests with joint maximization

Consequences of `siteModel_likelihoodRatioTests` with the guide's ten beta classes: both joint
likelihood ratio statistics are nonnegative, a rejection at `5%` means a statistic above `5.99`,
and every joint log-likelihood of M2a is at most `0`.
-/

@[expose] public section

set_option autoImplicit false

open Domains.Biology.Phylogenetics.SiteModelLRT
open WantedExt.Biology.SiteModelLRTWanted

namespace DomainsTest.Biology.Phylogenetics.SiteModelJointLRT

variable {Lf ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]

/-- With a positive-likelihood fit of each null model, both joint likelihood ratio statistics
`2Δℓ` are nonnegative. -/
example (D : CodonModelData Lf ι A) (hD : D.IsAdmissible) (estimateFreq : Bool) {n : ℕ}
    (X : Fin n → Lf → ι) (h1a : (jointSpace m1a D estimateFreq X).Nonempty)
    (h7 : (jointSpace (m7 10) D estimateFreq X).Nonempty) :
    0 ≤ 2 * (jointMaxLogLik m2a D estimateFreq X - jointMaxLogLik m1a D estimateFreq X) ∧
      0 ≤ 2 * (jointMaxLogLik (m8 10) D estimateFreq X -
        jointMaxLogLik (m7 10) D estimateFreq X) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨h₁, h₂⟩, -⟩ :=
    siteModel_likelihoodRatioTests D hD estimateFreq 10 (by norm_num) X h1a h7
  constructor <;> linarith

/-- At the `5%` level, the M1a–M2a test rejects only when `2Δℓ > 5.99`. -/
example (D : CodonModelData Lf ι A) (hD : D.IsAdmissible) (estimateFreq : Bool) {n : ℕ}
    (X : Fin n → Lf → ι) (h1a : (jointSpace m1a D estimateFreq X).Nonempty)
    (h7 : (jointSpace (m7 10) D estimateFreq X).Nonempty)
    (hrej : jointLRTRejects m1a m2a D estimateFreq X (5 / 100)) :
    5.99 < 2 * (jointMaxLogLik m2a D estimateFreq X - jointMaxLogLik m1a D estimateFreq X) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcrit, h5, -⟩ :=
    siteModel_likelihoodRatioTests D hD estimateFreq 10 (by norm_num) X h1a h7
  have h := ((hcrit (5 / 100) ⟨by norm_num, by norm_num⟩).2.1).1 hrej
  linarith [h5.1]

/-- Every joint fit of M2a has log-likelihood at most `0`, so the joint maximum of M2a is at
most `0`. -/
example (D : CodonModelData Lf ι A) (hD : D.IsAdmissible) (estimateFreq : Bool) {n : ℕ}
    (X : Fin n → Lf → ι) (h1a : (jointSpace m1a D estimateFreq X).Nonempty)
    (h7 : (jointSpace (m7 10) D estimateFreq X).Nonempty) :
    jointMaxLogLik m2a D estimateFreq X ≤ 0 := by
  obtain ⟨-, -, -, -, -, -, ⟨-, -, -, -, -, h2a, -⟩, -⟩ :=
    siteModel_likelihoodRatioTests D hD estimateFreq 10 (by norm_num) X h1a h7
  refine csSup_le (h2a.image _) ?_
  rintro _ ⟨p, ⟨hθ, hnu, -⟩, rfl⟩
  exact SiteModel.logLik_nonpos isAdmissible_m2a hnu.1 hθ X

end DomainsTest.Biology.Phylogenetics.SiteModelJointLRT
