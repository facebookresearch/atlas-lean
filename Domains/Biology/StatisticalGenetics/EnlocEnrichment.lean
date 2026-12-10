/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# ENLOC enrichment parameterization of colocalization priors

For one SNP, the categorical configuration prior has four cells indexed by the
complex-trait indicator `γ` and the molecular-trait indicator `d`. This module
defines the per-SNP mass `snpMass`, the marginals `molecularMass` and
`complexMass`, the conditional complex-trait probability `conditionalComplex`,
the log odds `logOdds`, and the logistic enrichment predicate `HasEnrichment`,
and proves `enrichment_parameterization`: finite log-odds enrichment holds
exactly for strictly positive four-cell priors with the stated coloc
conversion, determines the complex-trait marginal, identifies `α₁` as a log
odds ratio, and makes zero enrichment equivalent to prior independence.

Sources: A. Hukku et al., "Probabilistic colocalization of genetic variants
from complex and molecular traits: promise and limitations", American Journal
of Human Genetics 108 (2021), 25–35, Equations 1–5 and "Specification of
enrichment prior", https://doi.org/10.1016/j.ajhg.2020.11.012. The coloc
conversion is rederived from Equation 4. The source's evidence-dependent
sensitivity observations over enrichment values `[0, 5]` and recommendation to
estimate parameters by multiple imputation are empirical context.
-/

@[expose] public section

namespace WantedExt.Biology.EnlocEnrichmentWanted

open MathlibExt.Biology.StatisticalGenetics.FineMapping

/-- The per-SNP probability of complex-trait indicator `γ` and molecular-trait indicator `d`.
Trait 1 is molecular and trait 2 is complex. With one variant, the categorical configuration
prior has exactly four cells, so its null mass is the per-SNP `p₀₀`. -/
def snpMass (P : ColocPrior Unit) (γ d : Bool) : ℝ :=
  P.categoricalPrior (if d then some () else none, if γ then some () else none)

/-- The molecular-trait marginal probability at indicator `d`. -/
def molecularMass (P : ColocPrior Unit) (d : Bool) : ℝ :=
  snpMass P false d + snpMass P true d

/-- The complex-trait marginal probability at indicator `γ`. -/
def complexMass (P : ColocPrior Unit) (γ : Bool) : ℝ :=
  snpMass P γ false + snpMass P γ true

/-- Conditional complex-trait causality given molecular-trait indicator `d`.
The enrichment model requires positive mass for the conditioning event. -/
noncomputable def conditionalComplex (P : ColocPrior Unit) (d : Bool) : ℝ :=
  snpMass P true d / molecularMass P d

/-- Log odds, used on probabilities strictly between zero and one. -/
noncomputable def logOdds (p : ℝ) : ℝ := Real.log (p / (1 - p))

/-- The per-SNP prior `P` follows ENLOC's logistic enrichment model with real parameters `α₀` and `α₁`: for each molecular-trait indicator `d`, the marginal `molecularMass P d` is positive and the conditional complex-trait probability `conditionalComplex P d` equals `sigmoid (α₀ + α₁ d)`, with `d` read as 0 or 1. -/
def HasEnrichment (P : ColocPrior Unit) (α₀ α₁ : ℝ) : Prop :=
  ∀ d : Bool, 0 < molecularMass P d ∧
    conditionalComplex P d = Real.sigmoid (α₀ + α₁ * (if d then 1 else 0))

/-- The `(false, false)` cell is the categorical null mass. -/
private theorem snpMass_ff (P : ColocPrior Unit) :
    snpMass P false false = P.p0 := by
  unfold snpMass ColocPrior.categoricalPrior colocHypothesis
  simp

/-- The `(false, true)` cell is the trait-1-only weight. -/
private theorem snpMass_ft (P : ColocPrior Unit) :
    snpMass P false true = P.p1 := by
  unfold snpMass ColocPrior.categoricalPrior colocHypothesis
  simp

/-- The `(true, false)` cell is the trait-2-only weight. -/
private theorem snpMass_tf (P : ColocPrior Unit) :
    snpMass P true false = P.p2 := by
  unfold snpMass ColocPrior.categoricalPrior colocHypothesis
  simp

/-- The `(true, true)` cell is the shared weight; with one variant the two
causal variants coincide, so the configuration has hypothesis `h4`. -/
private theorem snpMass_tt (P : ColocPrior Unit) :
    snpMass P true true = P.p12 := by
  unfold snpMass ColocPrior.categoricalPrior colocHypothesis
  simp

/-- For one variant the categorical null mass is the remaining mass. -/
private theorem p0_eq (P : ColocPrior Unit) :
    P.p0 = 1 - P.p1 - P.p2 - P.p12 := by
  unfold ColocPrior.p0
  rw [Fintype.card_unit]
  ring

/-- The `d = false` molecular marginal is the sum of its two cells. -/
private theorem molecularMass_false (P : ColocPrior Unit) :
    molecularMass P false = P.p0 + P.p2 := by
  unfold molecularMass
  rw [snpMass_ff, snpMass_tf]

/-- The `d = true` molecular marginal is the sum of its two cells. -/
private theorem molecularMass_true (P : ColocPrior Unit) :
    molecularMass P true = P.p1 + P.p12 := by
  unfold molecularMass
  rw [snpMass_ft, snpMass_tt]

/-- The `γ = false` complex marginal is the sum of its two cells. -/
private theorem complexMass_false (P : ColocPrior Unit) :
    complexMass P false = P.p0 + P.p1 := by
  unfold complexMass
  rw [snpMass_ff, snpMass_ft]

/-- The `γ = true` complex marginal is the sum of its two cells. -/
private theorem complexMass_true (P : ColocPrior Unit) :
    complexMass P true = P.p2 + P.p12 := by
  unfold complexMass
  rw [snpMass_tf, snpMass_tt]

/-- The log odds of a sigmoid value recovers its argument, since
`sigmoid x / (1 - sigmoid x) = exp x`. -/
private theorem logOdds_sigmoid (x : ℝ) : logOdds (Real.sigmoid x) = x := by
  unfold logOdds
  have h1 : Real.sigmoid x * Real.exp (-x) = Real.sigmoid (-x) :=
    Real.sigmoid_mul_rexp_neg x
  have h2 : Real.sigmoid (-x) = 1 - Real.sigmoid x := Real.sigmoid_neg x
  have hexp_ne : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
  have hsig_ne : Real.sigmoid x ≠ 0 := (Real.sigmoid_pos _).ne'
  have hratio : Real.sigmoid x / (1 - Real.sigmoid x) = Real.exp x := by
    rw [← h2, ← h1]
    field_simp
    rw [← Real.exp_add]
    simp
  rw [hratio, Real.log_exp]

/-- The sigmoid of a log odds recovers a probability strictly between zero and
one, since `exp (log (p / (1 - p))) = p / (1 - p)`. -/
private theorem sigmoid_logOdds (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    Real.sigmoid (logOdds p) = p := by
  unfold logOdds
  have hratio_pos : 0 < p / (1 - p) := by positivity
  have hexp : Real.exp (Real.log (p / (1 - p))) = p / (1 - p) :=
    Real.exp_log hratio_pos
  unfold Real.sigmoid
  have hexp_neg : Real.exp (-Real.log (p / (1 - p))) = (1 - p) / p := by
    rw [Real.exp_neg, hexp]
    field_simp
  rw [hexp_neg]
  field_simp
  ring

/-- The `γ = true` cell is the conditional probability times the marginal. -/
private theorem snpMass_true_eq (P : ColocPrior Unit) (d : Bool)
    (hm : molecularMass P d ≠ 0) :
    snpMass P true d = conditionalComplex P d * molecularMass P d := by
  unfold conditionalComplex
  exact (div_mul_cancel₀ _ hm).symm

/-- The `γ = false` cell is one minus the conditional times the marginal. -/
private theorem snpMass_false_eq (P : ColocPrior Unit) (d : Bool)
    (hm : molecularMass P d ≠ 0) :
    snpMass P false d =
      (1 - conditionalComplex P d) * molecularMass P d := by
  have hmol : molecularMass P d =
      snpMass P false d + snpMass P true d := rfl
  have htrue : snpMass P true d =
      conditionalComplex P d * molecularMass P d :=
    snpMass_true_eq P d hm
  have hfalse : snpMass P false d =
      molecularMass P d - snpMass P true d := by
    rw [hmol]
    ring
  rw [hfalse, htrue]
  ring

/-- For positive `a` and `b`, the log odds of `a / (a + b)` is `log (a / b)`,
since `1 - a / (a + b) = b / (a + b)`. -/
private theorem logOdds_add_ratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    logOdds (a / (a + b)) = Real.log (a / b) := by
  have hab_ne : a + b ≠ 0 := by positivity
  have ha_ne : a ≠ 0 := ha.ne'
  have hb_ne : b ≠ 0 := hb.ne'
  have h1sub : 1 - a / (a + b) = b / (a + b) := by
    field_simp
    ring
  unfold logOdds
  rw [h1sub]
  have hratio : a / (a + b) / (b / (a + b)) = a / b := by
    field_simp
  rw [hratio]

/-- Enrichment makes every per-SNP cell positive: the `γ = true` cells are
sigmoid values times positive marginals, and the `γ = false` cells are one
minus those sigmoid values times the same marginals. -/
private theorem pos_of_enrichment (P : ColocPrior Unit) (α₀ α₁ : ℝ)
    (h : HasEnrichment P α₀ α₁) : ∀ γ d : Bool, 0 < snpMass P γ d := by
  intro γ d
  obtain ⟨hm_pos, hcond⟩ := h d
  have hm_ne : molecularMass P d ≠ 0 := hm_pos.ne'
  cases γ with
  | false =>
      rw [snpMass_false_eq P d hm_ne]
      have hsig_lt : conditionalComplex P d < 1 := by
        rw [hcond]
        exact Real.sigmoid_lt_one _
      have h1sub_pos : 0 < 1 - conditionalComplex P d := by linarith
      exact mul_pos h1sub_pos hm_pos
  | true =>
      rw [snpMass_true_eq P d hm_ne]
      have hsig_pos : 0 < conditionalComplex P d := by
        rw [hcond]
        exact Real.sigmoid_pos _
      exact mul_pos hsig_pos hm_pos

/-- A 2x2 table with total one and odds ratio one has independent cells: each
cell is the product of its row and column marginals. Each identity is the
marginal product minus the cell expressed through the total and the odds
difference. -/
private theorem indep_of_odds_eq (a b c d : ℝ)
    (htot : a + b + c + d = 1) (hodds : a * d = b * c) :
    a = (a + b) * (a + c) ∧
    b = (a + b) * (b + d) ∧
    c = (c + d) * (a + c) ∧
    d = (c + d) * (b + d) := by
  have hbc : b * c - a * d = 0 := by
    rw [← hodds]
    ring
  have had : a * d - b * c = 0 := by
    rw [hodds]
    ring
  have ha : a = (a + b) * (a + c) := by
    have hring : (a + b) * (a + c) =
        a * (a + b + c + d) + (b * c - a * d) := by ring
    rw [htot, hbc] at hring
    rw [mul_one, add_zero] at hring
    exact hring.symm
  have hb : b = (a + b) * (b + d) := by
    have hring : (a + b) * (b + d) =
        b * (a + b + c + d) + (a * d - b * c) := by ring
    rw [htot, had] at hring
    rw [mul_one, add_zero] at hring
    exact hring.symm
  have hc : c = (c + d) * (a + c) := by
    have hring : (c + d) * (a + c) =
        c * (a + b + c + d) + (a * d - b * c) := by ring
    rw [htot, had] at hring
    rw [mul_one, add_zero] at hring
    exact hring.symm
  have hd : d = (c + d) * (b + d) := by
    have hring : (c + d) * (b + d) =
        d * (a + b + c + d) + (b * c - a * d) := by ring
    rw [htot, hbc] at hring
    rw [mul_one, add_zero] at hring
    exact hring.symm
  exact ⟨ha, hb, hc, hd⟩

/-- Zero enrichment makes the odds ratio one: if `α₁ = log (p₁₂ * p₀ / (p₁ * p₂))`
vanishes for positive weights, then `p₀ * p₁₂ = p₁ * p₂`, since a positive real
has zero logarithm exactly when it equals one. -/
private theorem odds_of_alpha_zero (P : ColocPrior Unit) (α₁ : ℝ)
    (hp0_pos : 0 < P.p0) (hp1_pos : 0 < P.p1) (hp2_pos : 0 < P.p2)
    (hp12_pos : 0 < P.p12)
    (hα1 : α₁ = Real.log (P.p12 * P.p0 / (P.p1 * P.p2)))
    (hα1z : α₁ = 0) : P.p0 * P.p12 = P.p1 * P.p2 := by
  have hp1_ne : P.p1 ≠ 0 := hp1_pos.ne'
  have hp2_ne : P.p2 ≠ 0 := hp2_pos.ne'
  have hr_pos : 0 < P.p12 * P.p0 / (P.p1 * P.p2) :=
    div_pos (mul_pos hp12_pos hp0_pos) (mul_pos hp1_pos hp2_pos)
  have hlog0 : Real.log (P.p12 * P.p0 / (P.p1 * P.p2)) = 0 := by
    rw [← hα1, hα1z]
  have htri := Real.log_eq_zero.mp hlog0
  have hr1 : P.p12 * P.p0 / (P.p1 * P.p2) = 1 := by
    rcases htri with h0 | h1 | hm1
    · exfalso
      linarith
    · exact h1
    · exfalso
      linarith
  have hden_ne : P.p1 * P.p2 ≠ 0 := mul_ne_zero hp1_ne hp2_ne
  have hnum : P.p12 * P.p0 = P.p1 * P.p2 :=
    (div_eq_one_iff_eq hden_ne).mp hr1
  rw [mul_comm P.p0 P.p12]
  exact hnum

/-- Odds ratio one makes enrichment zero: if `p₁₂ * p₀ = p₁ * p₂` for nonzero
`p₁` and `p₂`, then `log (p₁₂ * p₀ / (p₁ * p₂)) = log 1 = 0`. -/
private theorem alpha_zero_of_odds (P : ColocPrior Unit) (α₁ : ℝ)
    (hp1_ne : P.p1 ≠ 0) (hp2_ne : P.p2 ≠ 0)
    (hα1 : α₁ = Real.log (P.p12 * P.p0 / (P.p1 * P.p2)))
    (hodds : P.p12 * P.p0 = P.p1 * P.p2) : α₁ = 0 := by
  have hden_ne : P.p1 * P.p2 ≠ 0 := mul_ne_zero hp1_ne hp2_ne
  have hr1 : P.p12 * P.p0 / (P.p1 * P.p2) = 1 :=
    (div_eq_one_iff_eq hden_ne).mpr hodds
  rw [hα1, hr1, Real.log_one]

/-- ENLOC's finite log-odds parameterization is equivalent to a strictly positive four-cell
per-SNP prior with the stated coloc parameter conversion. It gives the joint causal
probability, determines the complex-trait marginal from `(p_d, α₀, α₁)`, identifies `α₁` as
the log odds ratio of molecular causality conditional on complex-trait causality, and makes
zero enrichment equivalent to prior independence, as in eCAVIAR.

The domain of finite log odds is expressed by the equivalence, rather than interpreting
totalized real logarithms at zero as finite odds. `ColocPrior Unit` represents one SNP's
four-cell distribution; its categorical null mass agrees with `1 - p_mol - p_cx - p₁₂`.
This identification does not apply to a general regional `ColocPrior`.

Source: A. Hukku et al., "Probabilistic colocalization of genetic variants from complex and
molecular traits: promise and limitations", American Journal of Human Genetics 108 (2021),
25–35, Equations 1–5 and "Specification of enrichment prior",
https://doi.org/10.1016/j.ajhg.2020.11.012. The coloc conversion is rederived from Equation 4.
The source's evidence-dependent sensitivity observations over enrichment values `[0, 5]`
and recommendation to estimate parameters by multiple imputation are empirical context. -/
public theorem enrichment_parameterization (P : ColocPrior Unit) (α₀ α₁ : ℝ) :
    let p₀₀ := snpMass P false false
    let p_d := molecularMass P true
    let p_γ := complexMass P true
    (HasEnrichment P α₀ α₁ ↔
      (∀ γ d : Bool, 0 < snpMass P γ d) ∧
      α₀ = Real.log (P.p2 / p₀₀) ∧
      α₁ = Real.log (P.p12 * p₀₀ / (P.p1 * P.p2))) ∧
    (HasEnrichment P α₀ α₁ →
      (∀ d : Bool, logOdds (conditionalComplex P d) =
        α₀ + α₁ * (if d then 1 else 0)) ∧
      P.p12 = conditionalComplex P true * p_d ∧
      p_d = P.p1 + P.p12 ∧
      p₀₀ = 1 - P.p1 - P.p2 - P.p12 ∧
      p_γ = (1 - p_d) * Real.sigmoid α₀ + p_d * Real.sigmoid (α₀ + α₁) ∧
      α₁ = logOdds (snpMass P true true / complexMass P true) -
        logOdds (snpMass P false true / complexMass P false) ∧
      (α₁ = 0 ↔ ∀ γ d : Bool, snpMass P γ d = complexMass P γ * molecularMass P d) ∧
      (α₁ = 0 ↔ P.p12 = p_γ * p_d))
    := by
      have hff : snpMass P false false = P.p0 := snpMass_ff P
      have hft : snpMass P false true = P.p1 := snpMass_ft P
      have htf : snpMass P true false = P.p2 := snpMass_tf P
      have htt : snpMass P true true = P.p12 := snpMass_tt P
      have hp0 : P.p0 = 1 - P.p1 - P.p2 - P.p12 := p0_eq P
      have hmol_f : molecularMass P false = P.p0 + P.p2 := molecularMass_false P
      have hmol_t : molecularMass P true = P.p1 + P.p12 := molecularMass_true P
      have hcx_f : complexMass P false = P.p0 + P.p1 := complexMass_false P
      have hcx_t : complexMass P true = P.p2 + P.p12 := complexMass_true P
      have htot : P.p0 + P.p1 + P.p2 + P.p12 = 1 := by rw [hp0]; ring
      have hIff : HasEnrichment P α₀ α₁ ↔
          (∀ γ d : Bool, 0 < snpMass P γ d) ∧
          α₀ = Real.log (P.p2 / snpMass P false false) ∧
          α₁ = Real.log (P.p12 * snpMass P false false / (P.p1 * P.p2)) := by
        constructor
        · intro hEnr
          have hpos := pos_of_enrichment P α₀ α₁ hEnr
          have hp0_pos : 0 < P.p0 := by rw [← hff]; exact hpos false false
          have hp1_pos : 0 < P.p1 := by rw [← hft]; exact hpos false true
          have hp2_pos : 0 < P.p2 := by rw [← htf]; exact hpos true false
          have hp12_pos : 0 < P.p12 := by rw [← htt]; exact hpos true true
          have hp0_ne : P.p0 ≠ 0 := hp0_pos.ne'
          have hp1_ne : P.p1 ≠ 0 := hp1_pos.ne'
          have hp2_ne : P.p2 ≠ 0 := hp2_pos.ne'
          have hp12_ne : P.p12 ≠ 0 := hp12_pos.ne'
          obtain ⟨-, hcond_f⟩ := hEnr false
          obtain ⟨-, hcond_t⟩ := hEnr true
          have hcond_f' : conditionalComplex P false = Real.sigmoid α₀ := by
            simpa using hcond_f
          have hcond_t' : conditionalComplex P true =
              Real.sigmoid (α₀ + α₁) := by
            simpa using hcond_t
          have hlog_f : logOdds (conditionalComplex P false) =
              Real.log (P.p2 / P.p0) := by
            have hcond_eq : conditionalComplex P false =
                P.p2 / (P.p2 + P.p0) := by
              unfold conditionalComplex
              rw [htf, hmol_f, add_comm P.p0 P.p2]
            rw [hcond_eq]
            exact logOdds_add_ratio P.p2 P.p0 hp2_pos hp0_pos
          have hlog_t : logOdds (conditionalComplex P true) =
              Real.log (P.p12 / P.p1) := by
            have hcond_eq : conditionalComplex P true =
                P.p12 / (P.p12 + P.p1) := by
              unfold conditionalComplex
              rw [htt, hmol_t, add_comm P.p1 P.p12]
            rw [hcond_eq]
            exact logOdds_add_ratio P.p12 P.p1 hp12_pos hp1_pos
          have hα0_sig : logOdds (conditionalComplex P false) = α₀ := by
            rw [hcond_f']
            exact logOdds_sigmoid α₀
          have hα0 : α₀ = Real.log (P.p2 / P.p0) := by
            rw [← hlog_f, hα0_sig]
          have hα01_sig : logOdds (conditionalComplex P true) = α₀ + α₁ := by
            rw [hcond_t']
            exact logOdds_sigmoid (α₀ + α₁)
          have hα01 : α₀ + α₁ = Real.log (P.p12 / P.p1) := by
            rw [← hlog_t, hα01_sig]
          have hα1 : α₁ =
              Real.log (P.p12 * P.p0 / (P.p1 * P.p2)) := by
            have hsub : α₁ = Real.log (P.p12 / P.p1) -
                Real.log (P.p2 / P.p0) := by
              rw [← hα01, ← hα0]
              ring
            rw [hsub]
            rw [← Real.log_div (div_ne_zero hp12_ne hp1_ne)
              (div_ne_zero hp2_ne hp0_ne)]
            congr 1
            field_simp
          refine ⟨hpos, ?_, ?_⟩
          · rw [hff]
            exact hα0
          · rw [hff]
            exact hα1
        · rintro ⟨hpos, hα0, hα1⟩
          have hp0_pos : 0 < P.p0 := by rw [← hff]; exact hpos false false
          have hp1_pos : 0 < P.p1 := by rw [← hft]; exact hpos false true
          have hp2_pos : 0 < P.p2 := by rw [← htf]; exact hpos true false
          have hp12_pos : 0 < P.p12 := by rw [← htt]; exact hpos true true
          have hp0_ne : P.p0 ≠ 0 := hp0_pos.ne'
          have hp1_ne : P.p1 ≠ 0 := hp1_pos.ne'
          have hp2_ne : P.p2 ≠ 0 := hp2_pos.ne'
          have hp12_ne : P.p12 ≠ 0 := hp12_pos.ne'
          have hα0' : α₀ = Real.log (P.p2 / P.p0) := by
            rw [hff] at hα0
            exact hα0
          have hα1' : α₁ =
              Real.log (P.p12 * P.p0 / (P.p1 * P.p2)) := by
            rw [hff] at hα1
            exact hα1
          have hlog_f : logOdds (conditionalComplex P false) =
              Real.log (P.p2 / P.p0) := by
            have hcond_eq : conditionalComplex P false =
                P.p2 / (P.p2 + P.p0) := by
              unfold conditionalComplex
              rw [htf, hmol_f, add_comm P.p0 P.p2]
            rw [hcond_eq]
            exact logOdds_add_ratio P.p2 P.p0 hp2_pos hp0_pos
          have hlog_t : logOdds (conditionalComplex P true) =
              Real.log (P.p12 / P.p1) := by
            have hcond_eq : conditionalComplex P true =
                P.p12 / (P.p12 + P.p1) := by
              unfold conditionalComplex
              rw [htt, hmol_t, add_comm P.p1 P.p12]
            rw [hcond_eq]
            exact logOdds_add_ratio P.p12 P.p1 hp12_pos hp1_pos
          have hsum : α₀ + α₁ = Real.log (P.p12 / P.p1) := by
            rw [hα0', hα1']
            rw [← Real.log_mul (div_ne_zero hp2_ne hp0_ne)
              (div_ne_zero (mul_ne_zero hp12_ne hp0_ne)
                (mul_ne_zero hp1_ne hp2_ne))]
            congr 1
            field_simp
          intro d
          cases d with
          | false =>
              have hm_pos : 0 < molecularMass P false := by
                rw [hmol_f]
                exact add_pos hp0_pos hp2_pos
              refine ⟨hm_pos, ?_⟩
              have hlog : logOdds (conditionalComplex P false) = α₀ := by
                rw [hlog_f, ← hα0']
              have hcond_pos : 0 < conditionalComplex P false := by
                unfold conditionalComplex
                rw [htf, hmol_f]
                exact div_pos hp2_pos (add_pos hp0_pos hp2_pos)
              have hcond_lt : conditionalComplex P false < 1 := by
                unfold conditionalComplex
                rw [htf, hmol_f]
                rw [div_lt_one (add_pos hp0_pos hp2_pos)]
                linarith
              have hsig : conditionalComplex P false =
                  Real.sigmoid α₀ := by
                have h := sigmoid_logOdds _ hcond_pos hcond_lt
                rw [hlog] at h
                exact h.symm
              simpa using hsig
          | true =>
              have hm_pos : 0 < molecularMass P true := by
                rw [hmol_t]
                exact add_pos hp1_pos hp12_pos
              refine ⟨hm_pos, ?_⟩
              have hlog : logOdds (conditionalComplex P true) =
                  α₀ + α₁ := by
                rw [hlog_t, ← hsum]
              have hcond_pos : 0 < conditionalComplex P true := by
                unfold conditionalComplex
                rw [htt, hmol_t]
                exact div_pos hp12_pos (add_pos hp1_pos hp12_pos)
              have hcond_lt : conditionalComplex P true < 1 := by
                unfold conditionalComplex
                rw [htt, hmol_t]
                rw [div_lt_one (add_pos hp1_pos hp12_pos)]
                linarith
              have hsig : conditionalComplex P true =
                  Real.sigmoid (α₀ + α₁) := by
                have h := sigmoid_logOdds _ hcond_pos hcond_lt
                rw [hlog] at h
                exact h.symm
              simpa using hsig
      constructor
      · exact hIff
      · intro hEnr
        obtain ⟨hpos, -, hα1'⟩ := hIff.mp hEnr
        have hp0_pos : 0 < P.p0 := by rw [← hff]; exact hpos false false
        have hp1_pos : 0 < P.p1 := by rw [← hft]; exact hpos false true
        have hp2_pos : 0 < P.p2 := by rw [← htf]; exact hpos true false
        have hp12_pos : 0 < P.p12 := by rw [← htt]; exact hpos true true
        have hp0_ne : P.p0 ≠ 0 := hp0_pos.ne'
        have hp1_ne : P.p1 ≠ 0 := hp1_pos.ne'
        have hp2_ne : P.p2 ≠ 0 := hp2_pos.ne'
        have hp12_ne : P.p12 ≠ 0 := hp12_pos.ne'
        have hα1 : α₁ =
            Real.log (P.p12 * P.p0 / (P.p1 * P.p2)) := by
          rw [hff] at hα1'
          exact hα1'
        obtain ⟨hmf_pos, hcond_f⟩ := hEnr false
        obtain ⟨hmt_pos, hcond_t⟩ := hEnr true
        have hcond_f' : conditionalComplex P false =
            Real.sigmoid α₀ := by
          simpa using hcond_f
        have hcond_t' : conditionalComplex P true =
            Real.sigmoid (α₀ + α₁) := by
          simpa using hcond_t
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro d
          obtain ⟨_, hcond⟩ := hEnr d
          rw [hcond]
          exact logOdds_sigmoid _
        · have h1 : snpMass P true true =
              conditionalComplex P true * molecularMass P true :=
            snpMass_true_eq P true hmt_pos.ne'
          have h2 : P.p12 = conditionalComplex P true *
              molecularMass P true := by
            rw [← htt]
            exact h1
          exact h2
        · exact hmol_t
        · have h : snpMass P false false =
              1 - P.p1 - P.p2 - P.p12 := by
            rw [hff, hp0]
          exact h
        · have htf_eq : snpMass P true false =
              Real.sigmoid α₀ * molecularMass P false := by
            have h1 := snpMass_true_eq P false hmf_pos.ne'
            rw [hcond_f'] at h1
            exact h1
          have htt_eq : snpMass P true true =
              Real.sigmoid (α₀ + α₁) * molecularMass P true := by
            have h1 := snpMass_true_eq P true hmt_pos.ne'
            rw [hcond_t'] at h1
            exact h1
          have hmol_eq : molecularMass P false =
              1 - molecularMass P true := by
            linarith
          have hcx_eq : complexMass P true =
              snpMass P true false + snpMass P true true := rfl
          have h : complexMass P true = (1 - molecularMass P true) *
              Real.sigmoid α₀ + molecularMass P true *
              Real.sigmoid (α₀ + α₁) := by
            rw [hcx_eq, htf_eq, htt_eq, hmol_eq]
            ring
          exact h
        · have hq1_eq : snpMass P true true / complexMass P true =
              P.p12 / (P.p12 + P.p2) := by
            rw [htt, hcx_t, add_comm P.p2 P.p12]
          have hq0_eq : snpMass P false true / complexMass P false =
              P.p1 / (P.p1 + P.p0) := by
            rw [hft, hcx_f, add_comm P.p0 P.p1]
          have hlog1 : logOdds (snpMass P true true /
              complexMass P true) = Real.log (P.p12 / P.p2) := by
            rw [hq1_eq]
            exact logOdds_add_ratio _ _ hp12_pos hp2_pos
          have hlog0 : logOdds (snpMass P false true /
              complexMass P false) = Real.log (P.p1 / P.p0) := by
            rw [hq0_eq]
            exact logOdds_add_ratio _ _ hp1_pos hp0_pos
          rw [hlog1, hlog0, hα1]
          rw [← Real.log_div (div_ne_zero hp12_ne hp2_ne)
            (div_ne_zero hp1_ne hp0_ne)]
          congr 1
          field_simp
        · constructor
          · intro hα1z
            have hodds : P.p0 * P.p12 = P.p1 * P.p2 :=
              odds_of_alpha_zero P α₁ hp0_pos hp1_pos hp2_pos
                hp12_pos hα1 hα1z
            obtain ⟨ha, hb, hc, hd⟩ :=
              indep_of_odds_eq P.p0 P.p1 P.p2 P.p12 htot hodds
            intro γ d
            cases γ with
            | false =>
                cases d with
                | false =>
                    rw [hff, hcx_f, hmol_f]
                    exact ha
                | true =>
                    rw [hft, hcx_f, hmol_t]
                    exact hb
            | true =>
                cases d with
                | false =>
                    rw [htf, hcx_t, hmol_f]
                    exact hc
                | true =>
                    rw [htt, hcx_t, hmol_t]
                    exact hd
          · intro hind
            have ha : P.p0 = (P.p0 + P.p1) * (P.p0 + P.p2) := by
              have h := hind false false
              rw [hff, hcx_f, hmol_f] at h
              exact h
            have hb : P.p1 = (P.p0 + P.p1) * (P.p1 + P.p12) := by
              have h := hind false true
              rw [hft, hcx_f, hmol_t] at h
              exact h
            have hc : P.p2 = (P.p2 + P.p12) * (P.p0 + P.p2) := by
              have h := hind true false
              rw [htf, hcx_t, hmol_f] at h
              exact h
            have hd : P.p12 = (P.p2 + P.p12) * (P.p1 + P.p12) := by
              have h := hind true true
              rw [htt, hcx_t, hmol_t] at h
              exact h
            have h1 : P.p0 * P.p12 =
                ((P.p0 + P.p1) * (P.p0 + P.p2)) *
                ((P.p2 + P.p12) * (P.p1 + P.p12)) := by
              conv_lhs => rw [ha, hd]
            have h2 : P.p1 * P.p2 =
                ((P.p0 + P.p1) * (P.p0 + P.p2)) *
                ((P.p2 + P.p12) * (P.p1 + P.p12)) := by
              conv_lhs => rw [hb, hc]
              ring
            have hodds : P.p12 * P.p0 = P.p1 * P.p2 := by
              have h : P.p0 * P.p12 = P.p1 * P.p2 := by
                rw [h1, ← h2]
              rw [mul_comm P.p12 P.p0]
              exact h
            exact alpha_zero_of_odds P α₁ hp1_ne hp2_ne hα1 hodds
        · constructor
          · intro hα1z
            have hodds : P.p0 * P.p12 = P.p1 * P.p2 :=
              odds_of_alpha_zero P α₁ hp0_pos hp1_pos hp2_pos
                hp12_pos hα1 hα1z
            obtain ⟨-, -, -, hd⟩ :=
              indep_of_odds_eq P.p0 P.p1 P.p2 P.p12 htot hodds
            have h : P.p12 =
                complexMass P true * molecularMass P true := by
              rw [hcx_t, hmol_t]
              exact hd
            exact h
          · intro hass
            have hass' : P.p12 =
                (P.p2 + P.p12) * (P.p1 + P.p12) := by
              have h : P.p12 =
                  complexMass P true * molecularMass P true := hass
              rw [hcx_t, hmol_t] at h
              exact h
            have hdiff : P.p12 * P.p0 - P.p1 * P.p2 =
                P.p12 - (P.p2 + P.p12) * (P.p1 + P.p12) := by
              rw [hp0]
              ring
            have hRHS0 : P.p12 - (P.p2 + P.p12) * (P.p1 + P.p12) = 0 :=
              sub_eq_zero.mpr hass'
            have h0 : P.p12 * P.p0 - P.p1 * P.p2 = 0 := by
              rw [hdiff]
              exact hRHS0
            have hodds : P.p12 * P.p0 = P.p1 * P.p2 :=
              sub_eq_zero.mp h0
            exact alpha_zero_of_odds P α₁ hp1_ne hp2_ne hα1 hodds

end WantedExt.Biology.EnlocEnrichmentWanted
