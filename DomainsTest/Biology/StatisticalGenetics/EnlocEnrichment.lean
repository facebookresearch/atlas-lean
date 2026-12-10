/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.EnlocEnrichment

/-!
# Tests for ENLOC enrichment parameterization of colocalization priors

On an enriched prior with `p₁ = 1/10`, `p₂ = 1/5` and `p₁₂ = 1/20`, the
enrichment parameters are finite with nonzero `α₁ = log (13/8)`, the joint
causal probability factors through the conditional, and the complex-trait
marginal follows the law of total probability. On an independent prior with
`p₁ = 1/3`, `p₂ = 1/6` and `p₁₂ = 1/6`, the enrichment parameter vanishes and
each per-SNP cell is the product of its marginals. On a degenerate prior with
`p₁₂ = 0`, no finite enrichment parameters exist.

Sources: A. Hukku et al., "Probabilistic colocalization of genetic variants
from complex and molecular traits: promise and limitations", American Journal
of Human Genetics 108 (2021), 25–35, Equations 1–5 and "Specification of
enrichment prior", https://doi.org/10.1016/j.ajhg.2020.11.012. The coloc
conversion is rederived from Equation 4. The source's evidence-dependent
sensitivity observations over enrichment values `[0, 5]` and recommendation to
estimate parameters by multiple imputation are empirical context.
-/

namespace DomainsTest.Biology.EnlocEnrichment

open WantedExt.Biology.EnlocEnrichmentWanted
open MathlibExt.Biology.StatisticalGenetics.FineMapping

/-- An enriched prior with `p₁ = 1/10`, `p₂ = 1/5` and `p₁₂ = 1/20`, so the
null mass is `13/20` and every cell is positive. -/
private noncomputable def testEnriched : ColocPrior Unit where
  p1 := 1 / 10
  p2 := 1 / 5
  p12 := 1 / 20
  p1_nonneg := by norm_num
  p2_nonneg := by norm_num
  p12_nonneg := by norm_num
  sum_le_one := by
    rw [Fintype.card_unit]
    norm_num

/-- The `α₀` parameter of the enriched prior. -/
private noncomputable def testEnrichedA0 : ℝ :=
  Real.log (testEnriched.p2 / snpMass testEnriched false false)

/-- The `α₁` parameter of the enriched prior. -/
private noncomputable def testEnrichedA1 : ℝ :=
  Real.log (testEnriched.p12 * snpMass testEnriched false false /
    (testEnriched.p1 * testEnriched.p2))

/-- Every cell of the enriched prior is positive. -/
private theorem testEnriched_pos :
    ∀ γ d : Bool, 0 < snpMass testEnriched γ d := by
  intro γ d
  cases γ with
  | false =>
      cases d with
      | false =>
          unfold snpMass ColocPrior.categoricalPrior colocHypothesis
            ColocPrior.p0 testEnriched
          simp
          norm_num
      | true =>
          unfold snpMass ColocPrior.categoricalPrior colocHypothesis
            testEnriched
          simp
  | true =>
      cases d with
      | false =>
          unfold snpMass ColocPrior.categoricalPrior colocHypothesis
            testEnriched
          simp
      | true =>
          unfold snpMass ColocPrior.categoricalPrior colocHypothesis
            testEnriched
          simp

/-- The enriched prior follows the logistic enrichment model. -/
private theorem testEnriched_has :
    HasEnrichment testEnriched testEnrichedA0 testEnrichedA1 := by
  have h := enrichment_parameterization testEnriched testEnrichedA0
    testEnrichedA1
  exact h.1.mpr ⟨testEnriched_pos, rfl, rfl⟩

/-- An independent prior with `p₁ = 1/3`, `p₂ = 1/6` and `p₁₂ = 1/6`, so the
null mass is `1/3` and the odds ratio is one. -/
private noncomputable def testIndependent : ColocPrior Unit where
  p1 := 1 / 3
  p2 := 1 / 6
  p12 := 1 / 6
  p1_nonneg := by norm_num
  p2_nonneg := by norm_num
  p12_nonneg := by norm_num
  sum_le_one := by
    rw [Fintype.card_unit]
    norm_num

/-- The `α₀` parameter of the independent prior. -/
private noncomputable def testIndependentA0 : ℝ :=
  Real.log (testIndependent.p2 / snpMass testIndependent false false)

/-- The `α₁` parameter of the independent prior, which vanishes. -/
private noncomputable def testIndependentA1 : ℝ :=
  Real.log (testIndependent.p12 * snpMass testIndependent false false /
    (testIndependent.p1 * testIndependent.p2))

/-- Every cell of the independent prior is positive. -/
private theorem testIndependent_pos :
    ∀ γ d : Bool, 0 < snpMass testIndependent γ d := by
  intro γ d
  cases γ with
  | false =>
      cases d with
      | false =>
          unfold snpMass ColocPrior.categoricalPrior colocHypothesis
            ColocPrior.p0 testIndependent
          simp
          norm_num
      | true =>
          unfold snpMass ColocPrior.categoricalPrior colocHypothesis
            testIndependent
          simp
  | true =>
      cases d with
      | false =>
          unfold snpMass ColocPrior.categoricalPrior colocHypothesis
            testIndependent
          simp
      | true =>
          unfold snpMass ColocPrior.categoricalPrior colocHypothesis
            testIndependent
          simp

/-- The independent prior follows the logistic enrichment model. -/
private theorem testIndependent_has :
    HasEnrichment testIndependent testIndependentA0 testIndependentA1 := by
  have h := enrichment_parameterization testIndependent testIndependentA0
    testIndependentA1
  exact h.1.mpr ⟨testIndependent_pos, rfl, rfl⟩

/-- A degenerate prior with `p₁₂ = 0`: the shared cell vanishes. -/
private noncomputable def testDegenerate : ColocPrior Unit where
  p1 := 1 / 10
  p2 := 1 / 5
  p12 := 0
  p1_nonneg := by norm_num
  p2_nonneg := by norm_num
  p12_nonneg := by norm_num
  sum_le_one := by
    rw [Fintype.card_unit]
    norm_num

/-- The enriched log odds at `d = false` is `α₀`. -/
example : logOdds (conditionalComplex testEnriched false) = testEnrichedA0 := by
  have h := enrichment_parameterization testEnriched testEnrichedA0
    testEnrichedA1
  have hconseq := h.2 testEnriched_has
  have hlog := hconseq.1 false
  simpa using hlog

/-- The enriched log odds at `d = true` is `α₀ + α₁`. -/
example : logOdds (conditionalComplex testEnriched true) =
    testEnrichedA0 + testEnrichedA1 := by
  have h := enrichment_parameterization testEnriched testEnrichedA0
    testEnrichedA1
  have hconseq := h.2 testEnriched_has
  have hlog := hconseq.1 true
  simpa using hlog

/-- The enriched joint probability factors through the conditional. -/
example : testEnriched.p12 = conditionalComplex testEnriched true *
    molecularMass testEnriched true := by
  have h := enrichment_parameterization testEnriched testEnrichedA0
    testEnrichedA1
  have hconseq := h.2 testEnriched_has
  exact hconseq.2.1

/-- The enriched complex-trait marginal follows the law of total probability. -/
example : complexMass testEnriched true =
    (1 - molecularMass testEnriched true) * Real.sigmoid testEnrichedA0 +
    molecularMass testEnriched true *
      Real.sigmoid (testEnrichedA0 + testEnrichedA1) := by
  have h := enrichment_parameterization testEnriched testEnrichedA0
    testEnrichedA1
  have hconseq := h.2 testEnriched_has
  exact hconseq.2.2.2.2.1

/-- The enriched `α₁` is `log (13/8)`, hence nonzero. -/
example : testEnrichedA1 ≠ 0 := by
  have h13 : testEnrichedA1 = Real.log (13 / 8) := by
    unfold testEnrichedA1 testEnriched snpMass ColocPrior.categoricalPrior
      colocHypothesis ColocPrior.p0
    simp
    congr 1
    norm_num
  rw [h13]
  have hne1 : (13 : ℝ) / 8 ≠ 1 := by norm_num
  intro h0
  have htri := Real.log_eq_zero.mp h0
  rcases htri with h | h | h
  · linarith
  · exact hne1 h
  · linarith

/-- The independent `α₁` vanishes. -/
example : testIndependentA1 = 0 := by
  have harg : testIndependent.p12 *
      snpMass testIndependent false false /
      (testIndependent.p1 * testIndependent.p2) = 1 := by
    unfold testIndependent snpMass ColocPrior.categoricalPrior colocHypothesis
      ColocPrior.p0
    simp
    norm_num
  unfold testIndependentA1
  rw [harg, Real.log_one]

/-- The independent prior has independent per-SNP cells. -/
example : ∀ γ d : Bool, snpMass testIndependent γ d =
    complexMass testIndependent γ * molecularMass testIndependent d := by
  have hA1 : testIndependentA1 = 0 := by
    have harg : testIndependent.p12 *
        snpMass testIndependent false false /
        (testIndependent.p1 * testIndependent.p2) = 1 := by
      unfold testIndependent snpMass ColocPrior.categoricalPrior
        colocHypothesis ColocPrior.p0
      simp
      norm_num
    unfold testIndependentA1
    rw [harg, Real.log_one]
  have h := enrichment_parameterization testIndependent testIndependentA0
    testIndependentA1
  have hconseq := h.2 testIndependent_has
  exact hconseq.2.2.2.2.2.2.1.mp hA1

/-- The independent joint probability is the product of its marginals. -/
example : testIndependent.p12 = complexMass testIndependent true *
    molecularMass testIndependent true := by
  have hA1 : testIndependentA1 = 0 := by
    have harg : testIndependent.p12 *
        snpMass testIndependent false false /
        (testIndependent.p1 * testIndependent.p2) = 1 := by
      unfold testIndependent snpMass ColocPrior.categoricalPrior
        colocHypothesis ColocPrior.p0
      simp
      norm_num
    unfold testIndependentA1
    rw [harg, Real.log_one]
  have h := enrichment_parameterization testIndependent testIndependentA0
    testIndependentA1
  have hconseq := h.2 testIndependent_has
  exact hconseq.2.2.2.2.2.2.2.mp hA1

/-- A prior with a zero cell has no finite enrichment parameters. -/
example : ∀ α₀ α₁ : ℝ, ¬ HasEnrichment testDegenerate α₀ α₁ := by
  intro α₀ α₁ hEnr
  have h := enrichment_parameterization testDegenerate α₀ α₁
  have hpos := (h.1.mp hEnr).1
  have htt := hpos true true
  unfold testDegenerate snpMass ColocPrior.categoricalPrior colocHypothesis
    at htt
  simp at htt

/-- The enriched log odds ratio given complex-trait status is `log (13/8)`. -/
example : logOdds (snpMass testEnriched true true /
    complexMass testEnriched true) -
    logOdds (snpMass testEnriched false true /
      complexMass testEnriched false) = Real.log (13 / 8) := by
  have h := enrichment_parameterization testEnriched testEnrichedA0
    testEnrichedA1
  have hconseq := h.2 testEnriched_has
  have hlor := hconseq.2.2.2.2.2.1
  have hval : testEnrichedA1 = Real.log (13 / 8) := by
    unfold testEnrichedA1 testEnriched snpMass ColocPrior.categoricalPrior
      colocHypothesis ColocPrior.p0
    simp
    congr 1
    norm_num
  exact hlor.symm.trans hval

end DomainsTest.Biology.EnlocEnrichment
