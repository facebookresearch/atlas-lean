/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Diagnostics.BinaryObservation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Likelihood ratios and ontology phenotype scores

Exact Bayes updating, finite conditional independence, disease-mixture likelihoods,
and ontology ranking scores, with a finite example of dependent observations.

Source: P. N. Robinson, V. Ravanmehr, J. O. B. Jacobsen et al., "Interpretable clinical genomics
with a likelihood ratio paradigm", American Journal of Human Genetics 107 (2020), 403–417,
https://doi.org/10.1016/j.ajhg.2020.06.021, Material and Methods, Equations 1–9, and Discussion,
Limitations.
-/

@[expose] public section

namespace WantedExt.Biology.PhenotypeLikelihoodRatioWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.Diagnostics.BinaryObservation

/-- The real mass of `A` under `μ` conditioned on `B`, `(μ[|B]).real A`. If `A` or `B` is
measurable and `0 < μ B < ∞`, this is `μ.real (A ∩ B) / μ.real B`. If `μ B = 0` or `μ B = ∞`, it
is zero. -/
noncomputable def conditionalProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : Set Ω) : ℝ := (μ[|B]).real A

/-- The likelihood ratio `P(A | D) / P(A | Dᶜ)` of the event `A` for `D` (with `x / 0 = 0`). -/
noncomputable def likelihoodRatio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D A : Set Ω) : ℝ :=
  conditionalProbability μ A D / conditionalProbability μ A Dᶜ

/-- The PPV `ppv (p, a, 1 - b)` of prior `p` and likelihoods `a` (with the disease) and `b`
(without it), with `x / 0 = 0`. -/
noncomputable def rankingScore (p a b : ℝ) : ℝ := ppv (p, a, 1 - b)

/-- The recorded frequency `x` when `f h = some x`, and the default `1` when none is recorded. -/
def frequency {H : Type*} (f : H → Option ℝ) (h : H) : ℝ := (f h).getD 1

/-- The annotated terms `j ∈ annot` with `h ∈ anc j` (the annotated descendants of `h` when
`anc j` is the set of ancestors of `j`). -/
noncomputable def descendants {H : Type*} (annot : Finset H)
    (anc : H → Set H) (h : H) : Finset H := by
  classical
  exact annot.filter (fun j => h ∈ anc j)

/-- The annotated terms `j ∈ annot` having `h` among their children (`h ∈ child j`). -/
def parents {H : Type*} [DecidableEq H] (annot : Finset H)
    (child : H → Finset H) (h : H) : Finset H :=
  annot.filter (fun j => h ∈ child j)

/-- Maximum frequency on a nonempty finite collection of qualifying annotations. -/
noncomputable def maximumFrequency {H : Type*} (s : Finset H) (f : H → Option ℝ)
    (hs : s.Nonempty) : ℝ := s.sup' hs (frequency f)

/-- The average `(1/|database|) Σ_{d ∈ database} a d h` of the values `a d h`, and `0` for an
empty database. -/
noncomputable def background {H C : Type*} (database : Finset C)
    (a : C → H → ℝ) (h : H) : ℝ := (∑ d ∈ database, a d h) / database.card

private theorem conditionalProbability_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : Set Ω) (hB : MeasurableSet B) :
    conditionalProbability μ A B = μ.real (B ∩ A) / μ.real B := by
  simp only [conditionalProbability, Measure.real, cond_apply hB,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

private theorem conditionalProbability_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A B : Set Ω) (hB : MeasurableSet B) :
    conditionalProbability μ A B * μ.real B = μ.real (B ∩ A) := by
  simpa only [conditionalProbability, Measure.real, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (cond_mul_eq_inter hB A μ)

private theorem rankingScore_ratio (p a b : ℝ) (hb : b ≠ 0) :
    rankingScore p a b = p * (a / b) / ((1 - p) + p * (a / b)) := by
  have hn : p * (a / b) = (p * a) / b := by ring
  have hd : (1 - p) + p * (a / b) = (p * a + (1 - p) * b) / b := by
    field_simp
    ring
  rw [hd, hn, div_div_div_cancel_right₀ hb]
  simp [rankingScore, ppv]

private theorem rankingScore_bounds (p a b : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : rankingScore p a b ∈ Icc (0 : ℝ) 1 := by
  have hn : 0 ≤ p * a := mul_nonneg hp.1 ha
  have ht : 0 ≤ (1 - p) * b := mul_nonneg (sub_nonneg.mpr hp.2) hb
  have hd : 0 ≤ p * a + (1 - p) * b := add_nonneg hn ht
  simpa only [rankingScore, ppv, sub_sub_cancel, Set.mem_Icc] using
    And.intro (div_nonneg hn hd) (div_le_one_of_le₀ (le_add_of_nonneg_right ht) hd)

private theorem conditionalProbability_biInter {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Set Ω) (x : ι → Set Ω) (s : Finset ι)
    (hi : iIndepSet (fun i : s => x i) μ[|B]) :
    conditionalProbability μ (⋂ i ∈ s, x i) B =
      ∏ i ∈ s, conditionalProbability μ (x i) B := by
  classical
  have he : (⋂ i : s, x i) = ⋂ i ∈ s, x i := by
    ext ω
    simp
  have hm := hi.meas_biInter Finset.univ
  simp only [Finset.mem_univ, iInter_true, he] at hm
  have hr := congrArg ENNReal.toReal hm
  simp only [ENNReal.toReal_prod] at hr
  rw [← Finset.attach_eq_univ] at hr
  change (μ[|B]).real (⋂ i ∈ s, x i) =
    ∏ i ∈ s.attach, (fun j => (μ[|B]).real (x j)) i at hr
  exact hr.trans (Finset.prod_attach s (fun j => (μ[|B]).real (x j)))

private theorem card_mul_background {H C : Type*} (database : Finset C)
    (a : C → H → ℝ) (h : H) :
    (database.card : ℝ) * background database a h = ∑ d ∈ database, a d h := by
  by_cases he : database = ∅
  · simp [he, background]
  · have hc : (database.card : ℝ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    simp only [background]
    field_simp

/-- Exact likelihood-ratio updating, with the ontology scoring refinements of Robinson et al.
Conditional independence is required in both disease strata, for only the finitely many selected
observations. Bayes updating uses the true joint likelihoods; positive complement likelihood and
positive observed-event mass are the hypotheses used for a finite LR and a genuine posterior.

For ontology scores, finite annotation lists come from the finite database and child lists from
the ontology; the term universe need not be finite. Direct annotations take priority over ancestor
matches, which take priority over partial child matches. The child clause retains an explicit
qualifying parent index outside the maximum: it records a relation between the parent and
numerator, without selecting a parent, assuming equal child counts, or moving the penalty inside
the maximum. Unlisted numerator cases are constrained only by `0 ≤ a d h ≤ 1`. Model numerator
assignments are hypotheses, not claims about an arbitrary patient population. The exact complement
denominator is a disease-mixture average excluding the candidate; the source's uniform background
approximation includes the candidate.
Hypotheses: `μ` is a probability measure and the events are measurable; `anc` is the transitive
closure of the child relation, which is acyclic; frequencies and numerators lie in `[0, 1]`;
disease labels lie in `database` almost surely and the complement of the candidate has positive
mass; in the ranking clause `p ∈ [0, 1]` and every background value is positive.

The final finite probability model witnesses failure of calibration under dependent observations,
including failure with the exact marginal denominators. Thus the approximate PPV is a ranking
score; its numerical range does not establish calibration.

Source: P. N. Robinson, V. Ravanmehr, J. O. B. Jacobsen et al., "Interpretable clinical genomics
with a likelihood ratio paradigm", American Journal of Human Genetics 107 (2020), 403–417,
https://doi.org/10.1016/j.ajhg.2020.06.021, Material and Methods, Equations 1–9, and Discussion,
Limitations. -/
public theorem likelihoodRatio_posttest_and_phenotype_scores
    {Ω ι H C : Type*} [MeasurableSpace Ω] [DecidableEq ι] [DecidableEq H]
    [DecidableEq C] :
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (D A : Set Ω)
      (hD : MeasurableSet D) (hA : MeasurableSet A),
      likelihoodRatio μ D A = conditionalProbability μ A D /
        conditionalProbability μ A Dᶜ ∧
      (0 < μ.real Dᶜ →
        likelihoodRatio μ D A = conditionalProbability μ A D /
          (1 - conditionalProbability μ Aᶜ Dᶜ)) ∧
      (0 < conditionalProbability μ A Dᶜ → 0 < μ.real A →
        conditionalProbability μ D A =
          rankingScore (μ.real D) (conditionalProbability μ A D)
            (conditionalProbability μ A Dᶜ) ∧
        conditionalProbability μ D A =
          μ.real D * likelihoodRatio μ D A /
            ((1 - μ.real D) + μ.real D * likelihoodRatio μ D A) ∧
        conditionalProbability μ D A / (1 - conditionalProbability μ D A) =
          (μ.real D / (1 - μ.real D)) * likelihoodRatio μ D A)) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Set Ω) (x : ι → Set Ω)
      (s : Finset ι) (hD : MeasurableSet D)
      (hx : ∀ i ∈ s, MeasurableSet (x i))
      (hIndD : iIndepSet (fun i : s => x i) μ[|D])
      (hIndNotD : iIndepSet (fun i : s => x i) μ[|Dᶜ]),
      conditionalProbability μ (⋂ i ∈ s, x i) D =
        ∏ i ∈ s, conditionalProbability μ (x i) D ∧
      conditionalProbability μ (⋂ i ∈ s, x i) Dᶜ =
        ∏ i ∈ s, conditionalProbability μ (x i) Dᶜ ∧
      likelihoodRatio μ D (⋂ i ∈ s, x i) = ∏ i ∈ s, likelihoodRatio μ D (x i)) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (database : Finset C)
      (label : Ω → C) (event : H → Set Ω) (d : C)
      (hd : d ∈ database) (hlabel : ∀ e ∈ database, MeasurableSet {ω | label ω = e})
      (hsupport : μ {ω | label ω ∉ database} = 0)
      (hevent : ∀ h, MeasurableSet (event h))
      (hnotD : 0 < μ.real {ω | label ω ≠ d}),
      ∀ h,
        conditionalProbability μ (event h) {ω | label ω ≠ d} =
          ∑ e ∈ database.erase d,
            conditionalProbability μ (event h) {ω | label ω = e} *
              conditionalProbability μ {ω | label ω = e} {ω | label ω ≠ d}) ∧
    (∀ (database : Finset C) (annot : C → Finset H) (anc : H → Set H)
      (child : H → Finset H) (f : C → H → Option ℝ) (a : C → H → ℝ)
      (hanc : ∀ h j, h ∈ anc j ↔
        Relation.TransGen (fun u v => v ∈ child u) h j)
      (hdag : ∀ h, ¬ Relation.TransGen (fun u v => v ∈ child u) h h)
      (hf : ∀ d ∈ database, ∀ h, frequency (f d) h ∈ Icc (0 : ℝ) 1)
      (ha : ∀ d ∈ database, ∀ h, a d h ∈ Icc (0 : ℝ) 1)
      (hDirect : ∀ d ∈ database, ∀ h ∈ annot d, a d h = frequency (f d) h)
      (hAncestor : ∀ d ∈ database, ∀ h, h ∉ annot d →
        ∀ hs : (descendants (annot d) anc h).Nonempty,
          a d h = maximumFrequency (descendants (annot d) anc h) (f d) hs)
      (hChild : ∀ d ∈ database, ∀ h, h ∉ annot d →
        descendants (annot d) anc h = ∅ →
        ∀ hs : (parents (annot d) child h).Nonempty,
          ∃ j ∈ parents (annot d) child h,
            a d h = ((child j).card : ℝ)⁻¹ *
              maximumFrequency (parents (annot d) child h) (f d) hs),
      (∀ d ∈ database, ∀ h ∈ annot d,
        (f d h = none → a d h = 1) ∧
        ∀ b : ℝ, a d h / b = frequency (f d) h / b) ∧
      (∀ d ∈ database, ∀ h, h ∉ annot d →
        ∀ hs : (descendants (annot d) anc h).Nonempty,
          ∃ j ∈ descendants (annot d) anc h,
            a d h = frequency (f d) j ∧
            ∀ k ∈ descendants (annot d) anc h, frequency (f d) k ≤ a d h) ∧
      (∀ d ∈ database, ∀ h, h ∉ annot d →
        descendants (annot d) anc h = ∅ →
        ∀ hs : (parents (annot d) child h).Nonempty,
          ∃ j ∈ parents (annot d) child h,
            0 < (child j).card ∧
            ∀ b : ℝ, a d h / b =
              (((child j).card : ℝ)⁻¹ *
                maximumFrequency (parents (annot d) child h) (f d) hs) / b) ∧
      (∀ d ∈ database, ∀ h,
        (database.card : ℝ) * background database a h =
          a d h + ((database.erase d).card : ℝ) * background (database.erase d) a h) ∧
      (∀ (s : Finset ι) (h : ι → H) (d : C), d ∈ database →
        ∀ (p : ℝ), p ∈ Icc (0 : ℝ) 1 →
        (∀ i ∈ s, 0 < background database a (h i)) →
        rankingScore p (∏ i ∈ s, a d (h i))
            (∏ i ∈ s, background database a (h i)) =
          p * (∏ i ∈ s, a d (h i) / background database a (h i)) /
            ((1 - p) + p * (∏ i ∈ s, a d (h i) / background database a (h i))) ∧
        rankingScore p (∏ i ∈ s, a d (h i))
            (∏ i ∈ s, background database a (h i)) ∈ Icc (0 : ℝ) 1 ∧
        ∀ i ∈ s,
          (∏ k ∈ s, a d (h k) / background database a (h k)) =
            (a d (h i) / background database a (h i)) *
              ∏ k ∈ s.erase i, a d (h k) / background database a (h k))) ∧
    (∃ (ν : Measure (Fin 4)), IsProbabilityMeasure ν ∧
      ∃ (D A : Set (Fin 4)), MeasurableSet D ∧ MeasurableSet A ∧
        ν.real D = 1 / 2 ∧ 0 < ν.real A ∧
        conditionalProbability ν A D = 3 / 4 ∧
        conditionalProbability ν A Dᶜ = 1 / 4 ∧
        conditionalProbability ν D (A ∩ A) = 3 / 4 ∧
        ¬ iIndepSet (fun _ : Fin 2 => A) ν[|D] ∧
        ¬ iIndepSet (fun _ : Fin 2 => A) ν[|Dᶜ] ∧
        rankingScore (ν.real D) ((3 / 4) ^ 2) ((1 / 4) ^ 2) = 9 / 10 ∧
        rankingScore (ν.real D) ((3 / 4) ^ 2) (((3 / 4 + 1 / 4) / 2) ^ 2) =
          9 / 13 ∧
        rankingScore (ν.real D) ((3 / 4) ^ 2) ((1 / 4) ^ 2) ≠
          conditionalProbability ν D (A ∩ A) ∧
        rankingScore (ν.real D) ((3 / 4) ^ 2) (((3 / 4 + 1 / 4) / 2) ^ 2) ≠
          conditionalProbability ν D (A ∩ A))
    := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ _ D A hD hA
    refine ⟨rfl, ?_, ?_⟩
    · intro hc
      have hn : μ Dᶜ ≠ 0 := (measureReal_ne_zero_iff).mp hc.ne'
      let : IsProbabilityMeasure μ[|Dᶜ] := cond_isProbabilityMeasure hn
      have he : conditionalProbability μ Aᶜ Dᶜ = 1 - conditionalProbability μ A Dᶜ :=
        probReal_compl_eq_one_sub hA
      simp only [likelihoodRatio, he, sub_sub_cancel]
    · intro hb ht
      have hp : μ.real Dᶜ = 1 - μ.real D := probReal_compl_eq_one_sub hD
      have hpa := conditionalProbability_mul μ A D hD
      have hbc := conditionalProbability_mul μ A Dᶜ hD.compl
      have htotal : conditionalProbability μ A D * μ.real D +
          conditionalProbability μ A Dᶜ * (1 - μ.real D) = μ.real A := by
        rw [← hp, hpa, hbc, inter_comm D A, inter_comm Dᶜ A]
        exact measureReal_inter_add_sdiff hD
      have hpost : conditionalProbability μ D A =
          μ.real D * conditionalProbability μ A D / μ.real A := by
        rw [conditionalProbability_eq μ D A hA, inter_comm A D, ← hpa, mul_comm]
      have hscore : conditionalProbability μ D A =
          rankingScore (μ.real D) (conditionalProbability μ A D)
            (conditionalProbability μ A Dᶜ) := by
        rw [hpost]
        simp only [rankingScore, ppv, sub_sub_cancel]
        congr 1
        nlinarith [htotal]
      refine ⟨hscore, ?_, ?_⟩
      · rw [hscore, rankingScore_ratio _ _ _ hb.ne']
        rfl
      · have hr : 1 - conditionalProbability μ D A =
            (1 - μ.real D) * conditionalProbability μ A Dᶜ / μ.real A := by
          rw [hpost]
          field_simp
          nlinarith [htotal]
        rw [hr, hpost, likelihoodRatio]
        rw [div_div_div_cancel_right₀ ht.ne']
        exact (div_mul_div_comm (μ.real D) (1 - μ.real D)
          (conditionalProbability μ A D) (conditionalProbability μ A Dᶜ)).symm
  · intro μ _ D x s _ _ hIndD hIndNotD
    have hd := conditionalProbability_biInter μ D x s hIndD
    have hc := conditionalProbability_biInter μ Dᶜ x s hIndNotD
    refine ⟨hd, hc, ?_⟩
    simp only [likelihoodRatio, hd, hc, Finset.prod_div_distrib]
  · intro μ _ database label event d hd hlabel hsupport hevent _ h
    have hB : MeasurableSet {ω | label ω ≠ d} := (hlabel d hd).compl
    let ρ := μ.restrict (event h)
    have hz : ρ.real {ω | label ω ∉ database} = 0 := by
      apply (measureReal_eq_zero_iff).mpr
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hsupport) zero_le
    have he : label ⁻¹' (↑(database.erase d) : Set C) =
        {ω | label ω ≠ d} \ {ω | label ω ∉ database} := by
      ext ω
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_erase, Set.mem_sdiff,
        Set.mem_ofPred_eq, not_not]
    have hs : (∑ e ∈ database.erase d, μ.real ({ω | label ω = e} ∩ event h)) =
        μ.real ({ω | label ω ≠ d} ∩ event h) := by
      have hs := sum_measureReal_preimage_singleton (μ := ρ) (database.erase d)
        (fun e he => hlabel e (Finset.mem_erase.mp he).2)
      rw [he, measureReal_sdiff_null hz] at hs
      simpa only [ρ, measureReal_restrict_apply' (hevent h), Set.preimage,
        Set.mem_singleton_iff] using hs
    rw [conditionalProbability_eq μ (event h) _ hB, ← hs, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e he
    have hE := hlabel e (Finset.mem_erase.mp he).2
    have hi : {ω | label ω ≠ d} ∩ {ω | label ω = e} = {ω | label ω = e} := by
      apply Set.inter_eq_right.mpr
      intro ω hω
      change label ω ≠ d
      rw [hω]
      exact (Finset.mem_erase.mp he).1
    rw [conditionalProbability_eq μ {ω | label ω = e} _ hB, hi, ← mul_div_assoc,
      conditionalProbability_mul μ (event h) _ hE]
  · intro database annot anc child f a _ _ _ ha hDirect hAncestor hChild
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro d hd h hh
      rw [hDirect d hd h hh]
      exact ⟨fun he => by simp [frequency, he], fun _ => rfl⟩
    · intro d hd h hh hs
      obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' hs (frequency (f d))
      refine ⟨j, hj, (hAncestor d hd h hh hs).trans he, ?_⟩
      intro k hk
      rw [hAncestor d hd h hh hs]
      exact Finset.le_sup' (frequency (f d)) hk
    · intro d hd h hh he hs
      obtain ⟨j, hj, hjval⟩ := hChild d hd h hh he hs
      refine ⟨j, hj, ?_, fun b => by rw [hjval]⟩
      exact Finset.card_pos.mpr ⟨h, (Finset.mem_filter.mp hj).2⟩
    · intro d hd h
      rw [card_mul_background, card_mul_background]
      exact (Finset.add_sum_erase database (fun e => a e h) hd).symm
    · intro s h d hd p hp hb
      have hn : 0 ≤ ∏ i ∈ s, a d (h i) :=
        Finset.prod_nonneg fun i hi => (ha d hd (h i)).1
      have hbg : 0 < ∏ i ∈ s, background database a (h i) :=
        Finset.prod_pos hb
      refine ⟨?_, rankingScore_bounds _ _ _ hp hn hbg.le, ?_⟩
      · rw [rankingScore_ratio _ _ _ hbg.ne', Finset.prod_div_distrib]
      · intro i hi
        exact (Finset.mul_prod_erase s (fun k => a d (h k) /
          background database a (h k)) hi).symm
  · let ν : Measure (Fin 4) :=
        (3 / 8 : NNReal) • Measure.dirac 0 + (1 / 8 : NNReal) • Measure.dirac 1 +
          (1 / 8 : NNReal) • Measure.dirac 2 + (3 / 8 : NNReal) • Measure.dirac 3
    let D : Set (Fin 4) := {0, 1}
    let A : Set (Fin 4) := {0, 2}
    let : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
    have hν : IsProbabilityMeasure ν := by
      constructor
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp
      change ν.real Set.univ = 1
      dsimp only [ν]
      repeat rw [measureReal_add_apply]
      repeat rw [measureReal_nnreal_smul_apply]
      norm_num [Measure.real]
    let : IsProbabilityMeasure ν := hν
    have hD : MeasurableSet D := MeasurableSet.of_discrete
    have hA : MeasurableSet A := MeasurableSet.of_discrete
    have hp : ν.real D = 1 / 2 := by
      dsimp only [ν]
      repeat rw [measureReal_add_apply]
      repeat rw [measureReal_nnreal_smul_apply]
      norm_num [D, Measure.real, Measure.dirac_apply]
    have ht : ν.real A = 1 / 2 := by
      dsimp only [ν]
      repeat rw [measureReal_add_apply]
      repeat rw [measureReal_nnreal_smul_apply]
      norm_num [A, Measure.real, Measure.dirac_apply]
    have ha : conditionalProbability ν A D = 3 / 4 := by
      rw [conditionalProbability_eq ν A D hD]
      dsimp only [ν]
      repeat rw [measureReal_add_apply]
      repeat rw [measureReal_nnreal_smul_apply]
      norm_num [A, D, Measure.real, Measure.dirac_apply]
    have hb : conditionalProbability ν A Dᶜ = 1 / 4 := by
      rw [conditionalProbability_eq ν A Dᶜ hD.compl]
      dsimp only [ν]
      repeat rw [measureReal_add_apply]
      repeat rw [measureReal_nnreal_smul_apply]
      norm_num [A, D, Measure.real, Measure.dirac_apply]
    have hpost : conditionalProbability ν D (A ∩ A) = 3 / 4 := by
      rw [Set.inter_self, conditionalProbability_eq ν D A hA]
      dsimp only [ν]
      repeat rw [measureReal_add_apply]
      repeat rw [measureReal_nnreal_smul_apply]
      norm_num [A, D, Measure.real, Measure.dirac_apply]
    have hn (B : Set (Fin 4)) (hq : conditionalProbability ν A B ≠
        (conditionalProbability ν A B) ^ 2) :
        ¬ iIndepSet (fun _ : Fin 2 => A) ν[|B] := by
      intro hi
      have he : (⋂ _i ∈ ({0, 1} : Finset (Fin 2)), A) = A := by
        ext ω
        simp
      have hm := hi.meas_biInter ({0, 1} : Finset (Fin 2))
      rw [he] at hm
      have hr := congrArg ENNReal.toReal hm
      apply hq
      simpa [conditionalProbability, Measure.real, ENNReal.toReal_mul, pow_two] using hr
    have hr1 : rankingScore (ν.real D) ((3 / 4) ^ 2) ((1 / 4) ^ 2) = 9 / 10 := by
      norm_num [hp, rankingScore, ppv]
    have hr2 : rankingScore (ν.real D) ((3 / 4) ^ 2)
        (((3 / 4 + 1 / 4) / 2) ^ 2) = 9 / 13 := by
      norm_num [hp, rankingScore, ppv]
    refine ⟨ν, hν, D, A, hD, hA, hp, ?_, ha, hb, hpost, ?_, ?_, hr1, hr2, ?_, ?_⟩
    · rw [ht]
      norm_num
    · exact hn D (by rw [ha]; norm_num)
    · exact hn Dᶜ (by rw [hb]; norm_num)
    · rw [hr1, hpost]
      norm_num
    · rw [hr2, hpost]
      norm_num

end WantedExt.Biology.PhenotypeLikelihoodRatioWanted
