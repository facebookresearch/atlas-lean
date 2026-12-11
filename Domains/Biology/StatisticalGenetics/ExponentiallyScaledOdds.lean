/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Diagnostics.BinaryObservation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

/-!
# Exponentially scaled odds of pathogenicity

A sequence variant has prior probability of pathogenicity. Each evidence item is treated as
an odds of pathogenicity (a likelihood ratio), and conditionally independent items multiply
(a naive Bayes classifier). The four pathogenic strength levels are scaled exponentially
with a common exponent, benign levels take reciprocal odds, Bayes' rule in odds form gives
the posterior, and posterior thresholds give the five variant classes.

This module holds the six evidence categories (`EvidenceKind`), the odds of each category
(`evidenceOdds`), the category counts (`evidenceCount`), the likelihood ratio
(`likelihoodRatio`), the five variant classes (`Classification`), the posterior classifier
(`classify`), and the main theorem (`exponentially_scaled_odds`).

Source: S. V. Tavtigian et al., "Modeling the ACMG/AMP variant classification guidelines as a
Bayesian classification framework", Genetics in Medicine (2018), Methods Equations (1)–(2),
Results Equations (3)–(4), <https://doi.org/10.1038/gim.2017.210>;
S. Richards et al., "Standards and guidelines for the interpretation of sequence variants",
Genetics in Medicine (2015), <https://doi.org/10.1038/gim.2015.30>.
-/

@[expose] public section

namespace WantedExt.Biology.ExponentiallyScaledOddsWanted

open MeasureTheory ProbabilityTheory

/-- The six evidence categories of the exponentially scaled model: pathogenic supporting,
moderate, strong and very strong evidence, and benign supporting and benign strong evidence. -/
inductive EvidenceKind
  | supporting | moderate | strong | veryStrong | benignSupporting | benignStrong
  deriving DecidableEq

/-- The odds of each evidence category from four levels
$O_{\mathrm{Su}}, O_{\mathrm M}, O_{\mathrm{St}}, O_{\mathrm{VSt}}$: pathogenic supporting,
moderate, strong and very strong evidence take these four values, benign supporting evidence
takes $1/O_{\mathrm{Su}}$ and benign strong evidence $1/O_{\mathrm{St}}$ (with $1/0 = 0$). -/
noncomputable def evidenceOdds (O_Su O_M O_St O_VSt : ℝ) : EvidenceKind → ℝ
  | .supporting => O_Su
  | .moderate => O_M
  | .strong => O_St
  | .veryStrong => O_VSt
  | .benignSupporting => O_Su⁻¹
  | .benignStrong => O_St⁻¹

/-- Natural-number counts in the six evidence categories. -/
def evidenceCount (N_Su N_M N_St N_VSt N_BSu N_BSt : ℕ) : EvidenceKind → ℕ
  | .supporting => N_Su
  | .moderate => N_M
  | .strong => N_St
  | .veryStrong => N_VSt
  | .benignSupporting => N_BSu
  | .benignStrong => N_BSt

/-- The likelihood ratio $\mu(E \mid P) / \mu(E \mid P^c)$ of an evidence event $E$: its
conditional probability given the pathogenic status $P$ divided by its conditional probability
given the complement (with $x / 0 = 0$). -/
noncomputable def likelihoodRatio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P E : Set Ω) : ℝ :=
  (μ[|P]).real E / (μ[|Pᶜ]).real E

/-- The five variant classes: pathogenic, likely pathogenic, uncertain significance, likely
benign and benign. -/
inductive Classification
  | pathogenic | likelyPathogenic | likelyBenign | benign | uncertainSignificance
  deriving DecidableEq

/-- The class of a posterior probability $p$ of pathogenicity: pathogenic if $p > 0.99$, likely
pathogenic if $0.9 < p \le 0.99$, uncertain significance if $0.1 \le p \le 0.9$, likely benign
if $0.001 \le p < 0.1$, benign if $p < 0.001$. -/
noncomputable def classify (p : ℝ) : Classification := by
  classical
  exact if 99 / 100 < p then .pathogenic
    else if 9 / 10 < p then .likelyPathogenic
    else if p < 1 / 1000 then .benign
    else if p < 1 / 10 then .likelyBenign
    else .uncertainSignificance

private instance evidenceKindFintype : Fintype EvidenceKind :=
  ⟨{.supporting, .moderate, .strong, .veryStrong, .benignSupporting, .benignStrong},
   fun x => by cases x <;> simp⟩

/-- A product over evidence items grouped by kind: each fiber contributes its value raised
to the number of items of that kind. -/
private lemma prod_group_kinds {ι : Type*} [Fintype ι]
    (kind : ι → EvidenceKind) (g : EvidenceKind → ℝ) (N : EvidenceKind → ℕ)
    (hcounts : ∀ k, (Finset.univ.filter (fun i => kind i = k)).card = N k) :
    ∏ i, g (kind i) = g .supporting ^ N .supporting * (g .moderate ^ N .moderate *
      (g .strong ^ N .strong * (g .veryStrong ^ N .veryStrong *
        (g .benignSupporting ^ N .benignSupporting * g .benignStrong ^ N .benignStrong)))) := by
  have hfib := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (fun i _ => Finset.mem_univ (kind i)) (fun i => g (kind i))
  have hinner : ∀ j, (∏ i ∈ Finset.univ with kind i = j, g (kind i)) = g j ^ N j := by
    intro j
    have hcongr : ∏ i ∈ Finset.univ.filter (fun i => kind i = j), g (kind i)
        = ∏ i ∈ Finset.univ.filter (fun i => kind i = j), g j :=
      Finset.prod_congr rfl fun i (hi : i ∈ Finset.univ.filter (fun i => kind i = j)) => by
        rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.prod_const, hcounts j]
  have huniv : (Finset.univ : Finset EvidenceKind) =
      {.supporting, .moderate, .strong, .veryStrong, .benignSupporting, .benignStrong} := rfl
  rw [← hfib]
  simp only [hinner]
  rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]

/-- The five classification thresholds: each class holds exactly on its posterior interval. -/
private lemma classify_spec (p : ℝ) :
    (classify p = .pathogenic ↔ 99 / 100 < p) ∧
    (classify p = .likelyPathogenic ↔ 9 / 10 < p ∧ p ≤ 99 / 100) ∧
    (classify p = .likelyBenign ↔ 1 / 1000 ≤ p ∧ p < 1 / 10) ∧
    (classify p = .benign ↔ p < 1 / 1000) ∧
    (classify p = .uncertainSignificance ↔ 1 / 10 ≤ p ∧ p ≤ 9 / 10) := by
  unfold classify
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

set_option linter.unusedDecidableInType false in
/-- **Exponentially scaled odds of pathogenicity.** Evidence events are conditionally
independent given pathogenicity and given its complement. Their likelihood ratios multiply,
with pathogenic levels greater than one, common exponent `X > 1`, and reciprocal benign
levels. The six category counts give the combined exponent in the very-strong odds. Bayes'
rule gives the posterior and the five classification thresholds. At `X = 2` and very-strong
odds `350`, the exact levels are eighth, fourth and square roots of `350`, and `350` itself;
the displayed values `2.08`, `4.33`, `18.7` are rounded approximations.

The finite index type represents the finitely many evidence items in a classification.
Measurability and positive conditional evidence mass under the nonpathogenic status ensure
that the likelihood ratios and posterior have their probabilistic meaning. The PPV clause
uses `MathlibExt.Biology.Diagnostics.BinaryObservation.ppv_eq` with sensitivity equal to the
joint evidence probability given pathogenicity, and specificity equal to one minus the joint
evidence probability given nonpathogenicity.

Sources: S. V. Tavtigian et al., "Modeling the ACMG/AMP variant classification guidelines as a
Bayesian classification framework", Genetics in Medicine (2018), Methods Equations (1)–(2),
Results Equations (3)–(4), https://doi.org/10.1038/gim.2017.210;
S. Richards et al., "Standards and guidelines for the interpretation of sequence variants",
Genetics in Medicine (2015), https://doi.org/10.1038/gim.2015.30. -/
public theorem exponentially_scaled_odds
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Set Ω) (E : ι → Set Ω)
    (kind : ι → EvidenceKind) (P₀ X O_Su O_M O_St O_VSt : ℝ)
    (N_Su N_M N_St N_VSt N_BSu N_BSt : ℕ)
    (hP : MeasurableSet P) (hE : ∀ i, MeasurableSet (E i))
    (hprior : μ.real P = P₀) (hprior_pos : 0 < P₀) (hprior_lt_one : P₀ < 1)
    (hX : 1 < X)
    (hpathogenic : 1 < O_Su ∧ 1 < O_M ∧ 1 < O_St ∧ 1 < O_VSt)
    (hscale : O_Su ^ X = O_M ∧ O_M ^ X = O_St ∧ O_St ^ X = O_VSt)
    (hindep_P : iIndepSet E μ[|P]) (hindep_B : iIndepSet E μ[|Pᶜ])
    (hpositive : ∀ i, 0 < (μ[|Pᶜ]).real (E i))
    (hratios : ∀ i, likelihoodRatio μ P (E i) = evidenceOdds O_Su O_M O_St O_VSt (kind i))
    (hcounts : ∀ k, (Finset.univ.filter (fun i => kind i = k)).card =
      evidenceCount N_Su N_M N_St N_VSt N_BSu N_BSt k) :
    let jointEvidence := ⋂ i, E i
    let O_P := likelihoodRatio μ P jointEvidence
    let Post_P := (μ[|jointEvidence]).real P
    (∀ i, kind i = .benignSupporting ∨ kind i = .benignStrong →
      0 < likelihoodRatio μ P (E i) ∧ likelihoodRatio μ P (E i) < 1) ∧
    O_P = ∏ i, evidenceOdds O_Su O_M O_St O_VSt (kind i) ∧
    O_P = O_VSt ^ ((N_Su : ℝ) / X ^ (3 : ℕ) + (N_M : ℝ) / X ^ (2 : ℕ) +
      (N_St : ℝ) / X + (N_VSt : ℝ) - (N_BSu : ℝ) / X ^ (3 : ℕ) - (N_BSt : ℝ) / X) ∧
    0 < O_P ∧ 0 < Post_P ∧ Post_P < 1 ∧
    Post_P = MathlibExt.Biology.Diagnostics.BinaryObservation.ppv
      (P₀, (μ[|P]).real jointEvidence, 1 - (μ[|Pᶜ]).real jointEvidence) ∧
    Post_P = O_P * P₀ / ((O_P - 1) * P₀ + 1) ∧
    (classify Post_P = .pathogenic ↔ 99 / 100 < Post_P) ∧
    (classify Post_P = .likelyPathogenic ↔ 9 / 10 < Post_P ∧ Post_P ≤ 99 / 100) ∧
    (classify Post_P = .likelyBenign ↔ 1 / 1000 ≤ Post_P ∧ Post_P < 1 / 10) ∧
    (classify Post_P = .benign ↔ Post_P < 1 / 1000) ∧
    (classify Post_P = .uncertainSignificance ↔ 1 / 10 ≤ Post_P ∧ Post_P ≤ 9 / 10) ∧
    (X = 2 → O_VSt = 350 →
      O_Su = (350 : ℝ) ^ (1 / 8 : ℝ) ∧
      O_M = (350 : ℝ) ^ (1 / 4 : ℝ) ∧
      O_St = (350 : ℝ) ^ (1 / 2 : ℝ) ∧
      |O_Su - 2.08| < 0.005 ∧ |O_M - 4.33| < 0.005 ∧ |O_St - 18.7| < 0.05)
    := by
  obtain ⟨hSu1, hM1, hSt1, hVSt1⟩ := hpathogenic
  have hSu_pos : 0 < O_Su := lt_trans zero_lt_one hSu1
  have hM_pos : 0 < O_M := lt_trans zero_lt_one hM1
  have hSt_pos : 0 < O_St := lt_trans zero_lt_one hSt1
  have hVSt_pos : 0 < O_VSt := lt_trans zero_lt_one hVSt1
  have hSu_nonneg : 0 ≤ O_Su := le_of_lt hSu_pos
  have hM_nonneg : 0 ≤ O_M := le_of_lt hM_pos
  have hSt_nonneg : 0 ≤ O_St := le_of_lt hSt_pos
  have hVSt_nonneg : 0 ≤ O_VSt := le_of_lt hVSt_pos
  have hXne : X ≠ 0 := ne_of_gt (lt_trans zero_lt_one hX)
  have hX1 : X * (1 / X) = 1 := mul_one_div_cancel hXne
  have hJmeas : MeasurableSet (⋂ i, E i) := MeasurableSet.iInter hE
  have hnum_pos : ∀ i, 0 < (μ[|P]).real (E i) := by
    intro i
    have hden_pos := hpositive i
    have hden_ne : (μ[|Pᶜ]).real (E i) ≠ 0 := ne_of_gt hden_pos
    have hodd_pos : 0 < evidenceOdds O_Su O_M O_St O_VSt (kind i) := by
      cases kind i
      · exact hSu_pos
      · exact hM_pos
      · exact hSt_pos
      · exact hVSt_pos
      · exact inv_pos.mpr hSu_pos
      · exact inv_pos.mpr hSt_pos
    have hrat := hratios i
    simp only [likelihoodRatio] at hrat
    rw [div_eq_iff hden_ne] at hrat
    rw [hrat]
    exact mul_pos hodd_pos hden_pos
  have hjoint_P : (μ[|P]).real (⋂ i, E i) = ∏ i, (μ[|P]).real (E i) := by
    have h := hindep_P.meas_biInter Finset.univ
    have hbridge : (⋂ i, E i) = ⋂ i ∈ Finset.univ, E i := by simp
    simp only [measureReal_def]
    rw [hbridge, h, ENNReal.toReal_prod]
  have hjoint_B : (μ[|Pᶜ]).real (⋂ i, E i) = ∏ i, (μ[|Pᶜ]).real (E i) := by
    have h := hindep_B.meas_biInter Finset.univ
    have hbridge : (⋂ i, E i) = ⋂ i ∈ Finset.univ, E i := by simp
    simp only [measureReal_def]
    rw [hbridge, h, ENNReal.toReal_prod]
  have hse_pos : 0 < (μ[|P]).real (⋂ i, E i) := by
    rw [hjoint_P]
    exact Finset.prod_pos fun i _ => hnum_pos i
  have hsf_pos : 0 < (μ[|Pᶜ]).real (⋂ i, E i) := by
    rw [hjoint_B]
    exact Finset.prod_pos fun i _ => hpositive i
  have hbenign : ∀ i, kind i = .benignSupporting ∨ kind i = .benignStrong →
      0 < likelihoodRatio μ P (E i) ∧ likelihoodRatio μ P (E i) < 1 := by
    intro i hk
    rw [hratios i]
    rcases hk with h | h
    · rw [h]
      constructor
      · exact inv_pos.mpr hSu_pos
      · exact inv_lt_one_of_one_lt₀ hSu1
    · rw [h]
      constructor
      · exact inv_pos.mpr hSt_pos
      · exact inv_lt_one_of_one_lt₀ hSt1
  have hOP_prod : likelihoodRatio μ P (⋂ i, E i)
      = ∏ i, evidenceOdds O_Su O_M O_St O_VSt (kind i) := by
    have h1 : likelihoodRatio μ P (⋂ i, E i)
        = (μ[|P]).real (⋂ i, E i) / (μ[|Pᶜ]).real (⋂ i, E i) := rfl
    rw [h1, hjoint_P, hjoint_B, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => hratios i
  have hX2 : ((1 : ℝ) / X) * (1 / X) = 1 / X ^ (2 : ℕ) := by
    rw [div_mul_div_comm, one_mul, ← pow_two]
  have hX3 : ((1 : ℝ) / X ^ (2 : ℕ)) * (1 / X) = 1 / X ^ (3 : ℕ) := by
    rw [div_mul_div_comm, one_mul, show X ^ (3 : ℕ) = X ^ (2 : ℕ) * X by ring]
  have hSt : O_St = O_VSt ^ ((1 : ℝ) / X) := by
    calc O_St = O_St ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = O_St ^ (X * (1 / X)) := by rw [hX1]
      _ = (O_St ^ X) ^ ((1 : ℝ) / X) := Real.rpow_mul hSt_nonneg _ _
      _ = O_VSt ^ ((1 : ℝ) / X) := by rw [hscale.2.2]
  have hM : O_M = O_VSt ^ ((1 : ℝ) / X ^ (2 : ℕ)) := by
    have e1 : O_M = (O_M ^ X) ^ ((1 : ℝ) / X) := by
      calc O_M = O_M ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = O_M ^ (X * (1 / X)) := by rw [hX1]
        _ = (O_M ^ X) ^ ((1 : ℝ) / X) := Real.rpow_mul hM_nonneg _ _
    rw [e1, hscale.2.1, hSt, ← Real.rpow_mul hVSt_nonneg, hX2]
  have hSu : O_Su = O_VSt ^ ((1 : ℝ) / X ^ (3 : ℕ)) := by
    have e1 : O_Su = (O_Su ^ X) ^ ((1 : ℝ) / X) := by
      calc O_Su = O_Su ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = O_Su ^ (X * (1 / X)) := by rw [hX1]
        _ = (O_Su ^ X) ^ ((1 : ℝ) / X) := Real.rpow_mul hSu_nonneg _ _
    rw [e1, hscale.1, hM, ← Real.rpow_mul hVSt_nonneg, hX3]
  have hSu_inv : O_Su⁻¹ = O_VSt ^ (-(1 / X ^ (3 : ℕ))) := by
    rw [hSu, ← Real.rpow_neg hVSt_nonneg]
  have hSt_inv : O_St⁻¹ = O_VSt ^ (-(1 / X)) := by
    rw [hSt, ← Real.rpow_neg hVSt_nonneg]
  have cSu : O_Su ^ N_Su = O_VSt ^ ((N_Su : ℝ) / X ^ (3 : ℕ)) := by
    rw [hSu, ← Real.rpow_mul_natCast hVSt_nonneg]
    congr 1
    ring
  have cM : O_M ^ N_M = O_VSt ^ ((N_M : ℝ) / X ^ (2 : ℕ)) := by
    rw [hM, ← Real.rpow_mul_natCast hVSt_nonneg]
    congr 1
    ring
  have cSt : O_St ^ N_St = O_VSt ^ ((N_St : ℝ) / X) := by
    rw [hSt, ← Real.rpow_mul_natCast hVSt_nonneg]
    congr 1
    ring
  have cVSt : O_VSt ^ N_VSt = O_VSt ^ ((N_VSt : ℝ)) := by
    conv_lhs => rw [← Real.rpow_one O_VSt]
    rw [← Real.rpow_mul_natCast hVSt_nonneg]
    congr 1
    ring
  have cBSu : (O_Su⁻¹) ^ N_BSu = O_VSt ^ (-((N_BSu : ℝ) / X ^ (3 : ℕ))) := by
    rw [hSu_inv, ← Real.rpow_mul_natCast hVSt_nonneg]
    congr 1
    ring
  have cBSt : (O_St⁻¹) ^ N_BSt = O_VSt ^ (-((N_BSt : ℝ) / X)) := by
    rw [hSt_inv, ← Real.rpow_mul_natCast hVSt_nonneg]
    congr 1
    ring
  have hgroup : ∏ i, evidenceOdds O_Su O_M O_St O_VSt (kind i)
      = O_Su ^ N_Su * (O_M ^ N_M * (O_St ^ N_St * (O_VSt ^ N_VSt *
        ((O_Su⁻¹) ^ N_BSu * (O_St⁻¹) ^ N_BSt)))) := by
    have h := prod_group_kinds kind (evidenceOdds O_Su O_M O_St O_VSt)
      (evidenceCount N_Su N_M N_St N_VSt N_BSu N_BSt) hcounts
    simpa only [evidenceOdds, evidenceCount] using h
  have hOP_exp : likelihoodRatio μ P (⋂ i, E i) = O_VSt ^
      ((N_Su : ℝ) / X ^ (3 : ℕ) + (N_M : ℝ) / X ^ (2 : ℕ) +
      (N_St : ℝ) / X + (N_VSt : ℝ) - (N_BSu : ℝ) / X ^ (3 : ℕ) - (N_BSt : ℝ) / X) := by
    rw [hOP_prod, hgroup, cSu, cM, cSt, cVSt, cBSu, cBSt]
    simp only [← Real.rpow_add hVSt_pos]
    congr 1
    ring
  have hOP_pos : 0 < likelihoodRatio μ P (⋂ i, E i) := by
    rw [hOP_exp]
    exact Real.rpow_pos_of_pos hVSt_pos _
  have hPc : μ.real Pᶜ = 1 - P₀ := by
    rw [probReal_compl_eq_one_sub hP, hprior]
  have hP0 : P₀ ≠ 0 := ne_of_gt hprior_pos
  have h1P0 : (0 : ℝ) < 1 - P₀ := by linarith
  have hJP : μ.real ((⋂ i, E i) ∩ P) = P₀ * (μ[|P]).real (⋂ i, E i) := by
    have h1 : (μ[|P]).real (⋂ i, E i)
        = (μ P).toReal⁻¹ * (μ (P ∩ ⋂ i, E i)).toReal := by
      rw [measureReal_def, cond_apply hP, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp only [← measureReal_def] at h1
    rw [hprior] at h1
    have h2 : P₀ * (μ[|P]).real (⋂ i, E i) = μ.real (P ∩ ⋂ i, E i) := by
      rw [h1, ← mul_assoc, mul_inv_cancel₀ hP0, one_mul]
    rw [Set.inter_comm]
    exact h2.symm
  have hJB : μ.real ((⋂ i, E i) ∩ Pᶜ) = (1 - P₀) * (μ[|Pᶜ]).real (⋂ i, E i) := by
    have h1 : (μ[|Pᶜ]).real (⋂ i, E i)
        = (μ Pᶜ).toReal⁻¹ * (μ (Pᶜ ∩ ⋂ i, E i)).toReal := by
      rw [measureReal_def, cond_apply hP.compl, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp only [← measureReal_def] at h1
    rw [hPc] at h1
    have h2 : (1 - P₀) * (μ[|Pᶜ]).real (⋂ i, E i) = μ.real (Pᶜ ∩ ⋂ i, E i) := by
      rw [h1, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h1P0), one_mul]
    rw [Set.inter_comm]
    exact h2.symm
  have hJmass : μ.real (⋂ i, E i)
      = P₀ * (μ[|P]).real (⋂ i, E i) + (1 - P₀) * (μ[|Pᶜ]).real (⋂ i, E i) := by
    have hunion : (⋂ i, E i) = ((⋂ i, E i) ∩ P) ∪ ((⋂ i, E i) ∩ Pᶜ) :=
      (Set.inter_union_compl _ _).symm
    have hdisj : Disjoint ((⋂ i, E i) ∩ P) ((⋂ i, E i) ∩ Pᶜ) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
    have hmeas : MeasurableSet ((⋂ i, E i) ∩ Pᶜ) := hJmeas.inter hP.compl
    have hμ : μ (⋂ i, E i) = μ ((⋂ i, E i) ∩ P) + μ ((⋂ i, E i) ∩ Pᶜ) := by
      conv_lhs => rw [hunion]
      rw [measure_union hdisj hmeas]
    have hfin1 : μ ((⋂ i, E i) ∩ P) ≠ ⊤ := measure_ne_top _ _
    have hfin2 : μ ((⋂ i, E i) ∩ Pᶜ) ≠ ⊤ := measure_ne_top _ _
    rw [measureReal_def, hμ, ENNReal.toReal_add hfin1 hfin2]
    simp only [← measureReal_def]
    rw [hJP, hJB]
  have hA : 0 < P₀ * (μ[|P]).real (⋂ i, E i) := mul_pos hprior_pos hse_pos
  have hB : 0 < (1 - P₀) * (μ[|Pᶜ]).real (⋂ i, E i) := mul_pos h1P0 hsf_pos
  have hJpos : 0 < μ.real (⋂ i, E i) := by rw [hJmass]; linarith
  have hJne : μ (⋂ i, E i) ≠ 0 := by
    rintro hcon
    rw [measureReal_def, hcon] at hJpos
    simp at hJpos
  have hcore : (μ[|⋂ i, E i]).real P
      = P₀ * (μ[|P]).real (⋂ i, E i)
        / (P₀ * (μ[|P]).real (⋂ i, E i) + (1 - P₀) * (μ[|Pᶜ]).real (⋂ i, E i)) := by
    have h1 : (μ[|⋂ i, E i]).real P
        = (μ (⋂ i, E i)).toReal⁻¹ * (μ ((⋂ i, E i) ∩ P)).toReal := by
      rw [measureReal_def, cond_apply hJmeas, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [h1]
    simp only [← measureReal_def]
    rw [hJP, hJmass, div_eq_mul_inv]
    exact mul_comm _ _
  have hPost_pos : 0 < (μ[|⋂ i, E i]).real P := by
    rw [hcore]
    exact div_pos hA (by linarith)
  have hPost_lt : (μ[|⋂ i, E i]).real P < 1 := by
    rw [hcore, div_lt_one (by linarith :
      0 < P₀ * (μ[|P]).real (⋂ i, E i) + (1 - P₀) * (μ[|Pᶜ]).real (⋂ i, E i))]
    linarith
  have hppv : (μ[|⋂ i, E i]).real P = MathlibExt.Biology.Diagnostics.BinaryObservation.ppv
      (P₀, (μ[|P]).real (⋂ i, E i), 1 - (μ[|Pᶜ]).real (⋂ i, E i)) := by
    rw [MathlibExt.Biology.Diagnostics.BinaryObservation.ppv_eq]
    dsimp only
    rw [show (1 : ℝ) - (1 - (μ[|Pᶜ]).real (⋂ i, E i))
      = (μ[|Pᶜ]).real (⋂ i, E i) by ring]
    exact hcore
  have hbayes : (μ[|⋂ i, E i]).real P = likelihoodRatio μ P (⋂ i, E i) * P₀
      / ((likelihoodRatio μ P (⋂ i, E i) - 1) * P₀ + 1) := by
    have hO : likelihoodRatio μ P (⋂ i, E i)
        = (μ[|P]).real (⋂ i, E i) / (μ[|Pᶜ]).real (⋂ i, E i) := rfl
    rw [hO, hcore]
    have hsf_ne : (μ[|Pᶜ]).real (⋂ i, E i) ≠ 0 := ne_of_gt hsf_pos
    have hD_ne : P₀ * (μ[|P]).real (⋂ i, E i)
        + (1 - P₀) * (μ[|Pᶜ]).real (⋂ i, E i) ≠ 0 := ne_of_gt (by linarith)
    have hden : (((μ[|P]).real (⋂ i, E i) / (μ[|Pᶜ]).real (⋂ i, E i)) - 1) * P₀ + 1
        = (P₀ * (μ[|P]).real (⋂ i, E i)
          + (1 - P₀) * (μ[|Pᶜ]).real (⋂ i, E i)) / (μ[|Pᶜ]).real (⋂ i, E i) := by
      field_simp
      ring
    rw [hden]
    have hDf : (P₀ * (μ[|P]).real (⋂ i, E i)
        + (1 - P₀) * (μ[|Pᶜ]).real (⋂ i, E i)) / (μ[|Pᶜ]).real (⋂ i, E i) ≠ 0 :=
      div_ne_zero hD_ne hsf_ne
    field_simp
  obtain ⟨hc_path, hc_lpath, hc_lben, hc_ben, hc_unc⟩ :=
    classify_spec ((μ[|⋂ i, E i]).real P)
  have hcalib : X = 2 → O_VSt = 350 →
      O_Su = (350 : ℝ) ^ (1 / 8 : ℝ) ∧
      O_M = (350 : ℝ) ^ (1 / 4 : ℝ) ∧
      O_St = (350 : ℝ) ^ (1 / 2 : ℝ) ∧
      |O_Su - 2.08| < 0.005 ∧ |O_M - 4.33| < 0.005 ∧ |O_St - 18.7| < 0.05 := by
    intro hX2 hV350
    have eSt : O_St = (350 : ℝ) ^ ((1 / 2 : ℝ)) := by
      rw [hX2, hV350] at hSt
      exact hSt
    have eM : O_M = (350 : ℝ) ^ ((1 / 4 : ℝ)) := by
      rw [hX2, hV350] at hM
      rw [hM]
      congr 1
      norm_num
    have eSu : O_Su = (350 : ℝ) ^ ((1 / 8 : ℝ)) := by
      rw [hX2, hV350] at hSu
      rw [hSu]
      congr 1
      norm_num
    have bSt : |O_St - 18.7| < 0.05 := by
      rw [eSt]
      have hy2 : ((350 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 350 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [show ((1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hpos : (0 : ℝ) ≤ (350 : ℝ) ^ (1 / 2 : ℝ) :=
        le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
      have hlo : (18.65 : ℝ) < (350 : ℝ) ^ (1 / 2 : ℝ) := by
        by_contra hcon
        push Not at hcon
        have hle : ((350 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) ≤ (18.65) ^ (2 : ℕ) :=
          pow_le_pow_left₀ hpos hcon 2
        rw [hy2] at hle
        norm_num at hle
      have hhi : (350 : ℝ) ^ (1 / 2 : ℝ) < (18.75 : ℝ) := by
        by_contra hcon
        push Not at hcon
        have hle : (18.75 : ℝ) ^ (2 : ℕ) ≤ ((350 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hcon 2
        rw [hy2] at hle
        norm_num at hle
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    have bM : |O_M - 4.33| < 0.005 := by
      rw [eM]
      have hy4 : ((350 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 350 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [show ((1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hpos : (0 : ℝ) ≤ (350 : ℝ) ^ (1 / 4 : ℝ) :=
        le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
      have hlo : (4.325 : ℝ) < (350 : ℝ) ^ (1 / 4 : ℝ) := by
        by_contra hcon
        push Not at hcon
        have hle : ((350 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (4.325) ^ (4 : ℕ) :=
          pow_le_pow_left₀ hpos hcon 4
        rw [hy4] at hle
        norm_num at hle
      have hhi : (350 : ℝ) ^ (1 / 4 : ℝ) < (4.335 : ℝ) := by
        by_contra hcon
        push Not at hcon
        have hle : (4.335 : ℝ) ^ (4 : ℕ) ≤ ((350 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hcon 4
        rw [hy4] at hle
        norm_num at hle
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    have bSu : |O_Su - 2.08| < 0.005 := by
      rw [eSu]
      have hy8 : ((350 : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = 350 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [show ((1 / 8 : ℝ)) * ((8 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hpos : (0 : ℝ) ≤ (350 : ℝ) ^ (1 / 8 : ℝ) :=
        le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
      have hlo : (2.075 : ℝ) < (350 : ℝ) ^ (1 / 8 : ℝ) := by
        by_contra hcon
        push Not at hcon
        have hle : ((350 : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) ≤ (2.075) ^ (8 : ℕ) :=
          pow_le_pow_left₀ hpos hcon 8
        rw [hy8] at hle
        norm_num at hle
      have hhi : (350 : ℝ) ^ (1 / 8 : ℝ) < (2.085 : ℝ) := by
        by_contra hcon
        push Not at hcon
        have hle : (2.085 : ℝ) ^ (8 : ℕ) ≤ ((350 : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hcon 8
        rw [hy8] at hle
        norm_num at hle
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    exact ⟨eSu, eM, eSt, bSu, bM, bSt⟩
  exact ⟨hbenign, hOP_prod, hOP_exp, hOP_pos, hPost_pos, hPost_lt, hppv, hbayes,
    hc_path, hc_lpath, hc_lben, hc_ben, hc_unc, hcalib⟩

end WantedExt.Biology.ExponentiallyScaledOddsWanted
