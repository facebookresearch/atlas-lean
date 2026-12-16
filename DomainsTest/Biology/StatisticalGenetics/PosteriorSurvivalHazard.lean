/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.PosteriorSurvivalHazard
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Posterior survival and hazard tests

Corollaries check posterior hazard bounds, the zero-survival extension, and the
hazard-ordering conclusion. Concrete likelihoods distinguish absent information,
right censoring, and exact diagnosis under a matching rate-2 exponential density. A father–mother–child
pedigree with a genotyped, diagnosed father and a right-censored mother checks the prior,
phenotype-dependent posterior, posterior survival, and decreasing carrier weights. The mother
never develops disease when non-carrier and has exponential onset when a carrier. The child mixes
exponential carrier onset with non-carrier mass at infinite onset.

Source: G. Nuel, A. Lefebvre and O. Bouaziz, "Computing individual risks based on family
history in genetic disease in the presence of competing risks", Computational and
Mathematical Methods in Medicine 2017 (2017), 9193630, Section 2.1, Equation (1),
Section 2.2, Theorem 1, and Section 2.3, Theorem 2, Equations (9)–(10),
https://doi.org/10.1155/2017/9193630.
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.PosteriorSurvivalHazard

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.StatisticalGenetics.Kinship
open WantedExt.Biology.PosteriorSurvivalHazardWanted
open scoped ENNReal NNReal

private theorem posterior_corollary {n : ℕ} (P : Pedigree n) (i : Fin n) (founder : Fin n → PMF Genotype)
    (q : PMF (Fin n → Genotype))
    (hgenotype : ∀ x, q x = ∏ j, genotypeFactor P founder x j)
    (onset : Fin n → Genotype → ProbabilityMeasure ℝ≥0∞)
    (density : Fin n → Genotype → ℝ → ℝ≥0∞) (H : FamilyHistory n i)
    (hdensity : ∀ j : {j : Fin n // j ≠ i}, ∀ age,
      H.onsets j = .diagnosed age → ∀ g,
        Measurable (density j.1 g) ∧
        ((onset j.1 g : Measure ℝ≥0∞).restrict {a | a ≠ ∞}).map ENNReal.toReal =
          volume.withDensity (density j.1 g))
    (ν₀ ν₁ : ProbabilityMeasure ℝ≥0∞)
    (hcarrier : ∀ g, onset i g = if g = (fun _ => false) then ν₀ else ν₁)
    (τ : ℝ) (hτ : 0 ≤ τ) (hazard₀ hazard₁ : ℝ → ℝ)
    (hS₀ : 0 < survival ν₀ τ) (hS₁ : 0 < survival ν₁ τ)
    (hhazard₀ : HasHazardFrom (survival ν₀) hazard₀ τ)
    (hhazard₁ : HasHazardFrom (survival ν₁) hazard₁ τ)
    (hH : 0 < (historyLaw i q onset density H).real (unaffected τ)) :
    let Q := cond (historyLaw i q onset density H) (unaffected τ)
    let S := survival (Q.map Prod.snd)
    let w := fun t => carrierProbability (cond Q (unaffected t))
    S τ = 1 ∧
      ∃ hazard : ℝ → ℝ, HasHazardFrom S hazard τ ∧
        (∀ t ≥ τ, S t = 0 → hazard t = 0) ∧
        (∀ t ≥ τ, 0 < S t → hazard t ∈ Icc (min (hazard₀ t) (hazard₁ t))
          (max (hazard₀ t) (hazard₁ t))) ∧
        ((∀ t ≥ τ, hazard₀ t ≤ hazard₁ t) →
          ∀ u ≥ τ, ∀ v ≥ u, 0 < S v → w v ≤ w u) := by
  classical
  dsimp only
  rcases posterior_survival_hazard P i founder q hgenotype onset density H hdensity
    ν₀ ν₁ hcarrier τ hτ hazard₀ hazard₁ hS₀ hS₁ hhazard₀ hhazard₁ hH with
    ⟨hπ, hmix, hazard, hhazard, hformula, hw, hhmix, hanti⟩
  have hinit := hmix τ le_rfl
  simp only [div_self (ne_of_gt hS₀), div_self (ne_of_gt hS₁), mul_one] at hinit
  refine ⟨by linarith, hazard, hhazard, ?_, ?_, ?_⟩
  · intro t ht hz
    rw [hformula t ht, hz]
    simp
  · intro t ht hpos
    let w := carrierProbability (cond (cond (historyLaw i q onset density H)
      (unaffected τ)) (unaffected t))
    have hn : 0 ≤ w := measureReal_nonneg
    have hb : w ≤ 1 := measureReal_le_one
    rw [hhmix t ht hpos]
    constructor
    · have h₀ := min_le_left (hazard₀ t) (hazard₁ t)
      have h₁ := min_le_right (hazard₀ t) (hazard₁ t)
      change min (hazard₀ t) (hazard₁ t) ≤ w * hazard₁ t + (1 - w) * hazard₀ t
      nlinarith [mul_nonneg hn (sub_nonneg.mpr h₁),
        mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h₀)]
    · have h₀ := le_max_left (hazard₀ t) (hazard₁ t)
      have h₁ := le_max_right (hazard₀ t) (hazard₁ t)
      change w * hazard₁ t + (1 - w) * hazard₀ t ≤ max (hazard₀ t) (hazard₁ t)
      nlinarith [mul_nonneg hn (sub_nonneg.mpr h₁),
        mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h₀)]
  · intro horder u hu v huv hpos
    have hSu : 0 < survival ((cond (historyLaw i q onset density H)
        (unaffected τ)).map Prod.snd) u := by
      apply lt_of_lt_of_le hpos
      refine measureReal_mono (Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal huv)) ?_
      rw [Measure.map_apply measurable_snd measurableSet_Ioi]
      exact measure_ne_top _ _
    exact hanti horder ⟨hu, hSu⟩ ⟨hu.trans huv, hpos⟩ huv

private noncomputable def neverOnset : ProbabilityMeasure ℝ≥0∞ :=
  ⟨Measure.dirac ∞, inferInstance⟩

private theorem genotype_likelihoods : genotypeEvidence none (fun _ => true) = 1 ∧
    genotypeEvidence (some (fun _ => false)) (fun _ => true) = 0 ∧
    genotypeEvidence (some (fun _ => true)) (fun _ => true) = 1 := by
  have hne : (fun _ : Fin 2 => true) ≠ (fun _ => false) := by
    intro h
    have := congrFun h 0
    contradiction
  simp [genotypeEvidence, hne]

private noncomputable def exponentialOnset : ProbabilityMeasure ℝ≥0∞ :=
  ProbabilityMeasure.map (⟨expMeasure 1, isProbabilityMeasure_expMeasure (by norm_num)⟩)
    ENNReal.ofReal
private lemma exponential_survival (t : ℝ) (ht : 0 ≤ t) :
    survival exponentialOnset t = Real.exp (-t) := by
  change ((expMeasure 1).map ENNReal.ofReal).real (Ioi (ENNReal.ofReal t)) = _
  rw [Measure.real, Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi]
  have he : ENNReal.ofReal ⁻¹' Ioi (ENNReal.ofReal t) = Ioi t := by
    ext x
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht
  rw [he]
  change (expMeasure 1).real (Ioi t) = _
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq (by norm_num), ite_eq_left ht]
  simp
private lemma exponential_tail (t : ℝ) (ht : 0 ≤ t) :
    exponentialOnset (Ioi (ENNReal.ofReal t)) = ENNReal.ofReal (Real.exp (-t)) := by
  rw [← exponential_survival t ht]
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact (ENNReal.ofReal_toReal (measure_ne_top (exponentialOnset : Measure ℝ≥0∞)
    (Ioi (ENNReal.ofReal t)))).symm
private noncomputable def rapidOnset : ProbabilityMeasure ℝ≥0∞ :=
  ProbabilityMeasure.map (⟨expMeasure 2, isProbabilityMeasure_expMeasure (by norm_num)⟩)
    ENNReal.ofReal
private lemma rapid_survival (t : ℝ) (ht : 0 ≤ t) :
    survival rapidOnset t = Real.exp (-(2 * t)) := by
  change ((expMeasure 2).map ENNReal.ofReal).real (Ioi (ENNReal.ofReal t)) = _
  rw [Measure.real, Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi]
  have he : ENNReal.ofReal ⁻¹' Ioi (ENNReal.ofReal t) = Ioi t := by
    ext x
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht
  rw [he]
  change (expMeasure 2).real (Ioi t) = _
  have : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq (by norm_num), ite_eq_left ht]
  simp
private lemma rapid_tail (t : ℝ) (ht : 0 ≤ t) :
    rapidOnset (Ioi (ENNReal.ofReal t)) = ENNReal.ofReal (Real.exp (-(2 * t))) := by
  rw [← rapid_survival t ht]
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact (ENNReal.ofReal_toReal (measure_ne_top (rapidOnset : Measure ℝ≥0∞)
    (Ioi (ENNReal.ofReal t)))).symm
private theorem onset_likelihoods :
    onsetEvidence rapidOnset (exponentialPDF 2) .unobserved = 1 ∧
    onsetEvidence rapidOnset (exponentialPDF 2) (.diseaseFree 1) =
      ENNReal.ofReal (Real.exp (-2)) ∧
    onsetEvidence rapidOnset (exponentialPDF 2) (.diagnosed 1) =
      ENNReal.ofReal (2 * Real.exp (-2)) ∧
    ENNReal.ofReal (Real.exp (-2)) < ENNReal.ofReal (2 * Real.exp (-2)) ∧
    ENNReal.ofReal (2 * Real.exp (-2)) < 1 := by
  have hr : 2 * Real.exp (-2) < 1 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 2)]
    have he := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
    linarith
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simpa [onsetEvidence] using rapid_tail 1 (by norm_num)
  · simp [onsetEvidence, exponentialPDF_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)]
  · exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by
      nlinarith [Real.exp_pos (-2)])
  · exact (ENNReal.ofReal_lt_one).mpr hr
private lemma never_survival (t : ℝ) : survival neverOnset t = 1 := by
  simp [survival, neverOnset]
private lemma never_hazard : HasHazardFrom (survival neverOnset) (fun _ => 0) 1 := by
  constructor
  · intro t ht
    norm_num
  · intro t ht
    simp [never_survival]
private lemma exponential_hazard :
    HasHazardFrom (survival exponentialOnset) (fun _ => 1) 1 := by
  constructor
  · intro t ht
    norm_num
  · intro t ht
    have hi : IntervalIntegrable (fun u : ℝ => Real.exp (-u)) volume 1 t :=
      (Real.continuous_exp.comp continuous_id.neg).intervalIntegrable _ _
    have he (u : ℝ) (hu : u ∈ uIcc 1 t) :
        Real.exp (-u) = survival exponentialOnset u * 1 := by
      rw [uIcc_of_le ht] at hu
      rw [exponential_survival u (by linarith [hu.1]), mul_one]
    refine ⟨IntervalIntegrable.congr (fun u hu => he u (uIoc_subset_uIcc hu)) hi, ?_⟩
    rw [exponential_survival 1 (by norm_num), exponential_survival t (by linarith)]
    calc
      Real.exp (-1) - Real.exp (-t) = ∫ u in 1..t, Real.exp (-u) := by
        have hd (x : ℝ) (_ : x ∈ uIcc 1 t) :
            HasDerivAt (fun a => -Real.exp (-a)) (Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg_exp_mul_exp (r := 1) (x := x))
        linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      _ = ∫ u in 1..t, survival exponentialOnset u * 1 :=
        intervalIntegral.integral_congr he
private lemma sum_genotypes (f : Genotype → ℝ≥0∞) :
    ∑ g, f g = f ![false, false] + f ![false, true] +
      f ![true, false] + f ![true, true] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp f, Fintype.sum_prod_type]
  simp [finTwoArrowEquiv_symm_apply, add_comm, add_assoc]
private lemma sum_family (f : (Fin 3 → Genotype) → ℝ≥0∞) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  rw [← (Fin.consEquiv (fun _ : Fin 3 => Genotype)).sum_comp f,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ y, f (Fin.cons a y)) = _
  rw [← (finTwoArrowEquiv Genotype).symm.sum_comp (fun y => f (Fin.cons a y)),
    Fintype.sum_prod_type]
  rfl
private def trioPedigree : Pedigree 3 :=
  ⟨fun j => if j = 2 then some ![0, 1] else none, by
    intro i g h k
    split_ifs at h with hi
    · subst i
      cases h
      fin_cases k <;> decide⟩
private noncomputable def founderPrior : PMF Genotype :=
  PMF.ofFintype (fun _ => 1 / 4) (by
    norm_num [Fintype.card_fun, Genotype]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
private noncomputable def trioPrior : PMF (Fin 3 → Genotype) :=
  PMF.ofFintype (fun x => (1 / 16) * transmission (x 0) (x 1) (x 2)) (by
    rw [sum_family]
    norm_num [sum_genotypes, transmission, Fin.sum_univ_two, funext_iff,
      Fin.forall_fin_two]
    have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4 : ℝ) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    have h16 : (16 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 16 : ℝ) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    simp only [h4, h16]
    norm_num [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul])
private lemma trio_genotype (x : Fin 3 → Genotype) :
    trioPrior x = ∏ j, genotypeFactor trioPedigree (fun _ => founderPrior) x j := by
  norm_num [trioPrior, genotypeFactor, trioPedigree, founderPrior, Fin.prod_univ_succ]
  have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4 : ℝ) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  have h16 : (16 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 16 : ℝ) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [h4, h16, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num
private noncomputable def familyOnset (j : Fin 3) (g : Genotype) : ProbabilityMeasure ℝ≥0∞ :=
  if j = 2 then (if g = (fun _ => false) then neverOnset else exponentialOnset)
  else if j = 1 ∧ g = (fun _ => false) then neverOnset else exponentialOnset
private def observedHistory : FamilyHistory 3 2 :=
  ⟨fun j => if j = 0 then some (fun _ => false) else none,
    fun j => if j.1 = 0 then .diagnosed 1 else .diseaseFree 1⟩
private noncomputable def familyDensity (j : Fin 3) (g : Genotype) : ℝ → ℝ≥0∞ :=
  if j = 1 ∧ g = (fun _ => false) then (fun _ => 0) else exponentialPDF 1
private lemma exponential_density :
    Measurable (exponentialPDF 1) ∧
      ((exponentialOnset : Measure ℝ≥0∞).restrict {a | a ≠ ∞}).map ENNReal.toReal =
        volume.withDensity (exponentialPDF 1) := by
  constructor
  · exact ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  · change (((expMeasure 1).map ENNReal.ofReal).restrict {a | a ≠ ∞}).map
        ENNReal.toReal = _
    have hs : MeasurableSet {a : ℝ≥0∞ | a ≠ ∞} :=
      (measurableSet_eq_fun measurable_id measurable_const).compl
    rw [Measure.restrict_map ENNReal.measurable_ofReal hs]
    have hp : ENNReal.ofReal ⁻¹' {a : ℝ≥0∞ | a ≠ ∞} = univ := by
      ext x
      simp
    rw [hp, Measure.restrict_univ, Measure.map_map ENNReal.measurable_toReal
      ENNReal.measurable_ofReal]
    have hae : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
      rw [ae_iff]
      simp only [not_le]
      change (expMeasure 1) (Iio 0) = 0
      rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
      exact lintegral_exponentialPDF_of_nonpos (r := 1) le_rfl
    have he : ENNReal.toReal ∘ ENNReal.ofReal =ᵐ[expMeasure 1] id := by
      filter_upwards [hae] with x hx
      exact ENNReal.toReal_ofReal hx
    rw [Measure.map_congr he, Measure.map_id]
    rfl
private lemma never_density :
    Measurable (fun _ : ℝ => (0 : ℝ≥0∞)) ∧
      ((neverOnset : Measure ℝ≥0∞).restrict {a | a ≠ ∞}).map ENNReal.toReal =
        volume.withDensity (fun _ => 0) := by
  constructor
  · exact measurable_const
  · simp [neverOnset, restrict_dirac]
private lemma family_density : ∀ j : {j : Fin 3 // j ≠ 2}, ∀ age,
    observedHistory.onsets j = .diagnosed age → ∀ g,
      Measurable (familyDensity j.1 g) ∧
        ((familyOnset j.1 g : Measure ℝ≥0∞).restrict {a | a ≠ ∞}).map ENNReal.toReal =
          volume.withDensity (familyDensity j.1 g) := by
  intro j age _ g
  by_cases hg : j.1 = 1 ∧ g = (fun _ => false)
  · simpa [familyOnset, familyDensity, j.2, hg] using never_density
  · simpa [familyOnset, familyDensity, j.2, hg] using exponential_density
private lemma family_phenotypes (x : Fin 3 → Genotype) :
    (∏ j : {j : Fin 3 // j ≠ 2}, onsetEvidence (familyOnset j.1 (x j.1))
      (familyDensity j.1 (x j.1)) (observedHistory.onsets j)) =
        ENNReal.ofReal (Real.exp (-1)) *
          (if x 1 = (fun _ => false) then 1 else ENNReal.ofReal (Real.exp (-1))) := by
  classical
  let f : Fin 3 → ℝ≥0∞ := fun j => onsetEvidence (familyOnset j (x j))
    (familyDensity j (x j)) (if j = 0 then .diagnosed 1 else .diseaseFree 1)
  change (∏ j : {j : Fin 3 // j ≠ 2}, f j.1) = _
  rw [← Finset.prod_subtype {0, 1} (by intro j; fin_cases j <;> decide) f]
  have he : (exponentialOnset : Measure ℝ≥0∞) (Ioi 1) =
      ENNReal.ofReal (Real.exp (-1)) := by
    simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.ofReal_one] using exponential_tail 1 (by norm_num)
  by_cases hx : x 1 = (fun _ => false)
  · simp [f, familyOnset, familyDensity, hx, onsetEvidence, neverOnset,
      exponentialPDF_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)]
  · simp [f, familyOnset, familyDensity, hx, onsetEvidence,
      exponentialPDF_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num),
      he]
private lemma family_tails (t : ℝ) (ht : 0 ≤ t) :
    let μ := historyLaw 2 trioPrior familyOnset familyDensity observedHistory
    μ (unaffected t) = ENNReal.ofReal (Real.exp (-1) / 16 * (1 + Real.exp (-1) + 2 * Real.exp (-1) * Real.exp (-t))) ∧
      μ (unaffected t ∩ {z | z.1 ≠ (fun _ => false)}) =
        ENNReal.ofReal (Real.exp (-1) ^ 2 / 8 * Real.exp (-t)) := by
  classical
  dsimp only
  have heval (B : Set Genotype) :
      historyLaw 2 trioPrior familyOnset familyDensity observedHistory
        (B ×ˢ Ioi (ENNReal.ofReal t)) =
      ∑ x : Fin 3 → Genotype,
        (trioPrior x * (∏ j, genotypeEvidence (observedHistory.genotypes j) (x j)) *
          (ENNReal.ofReal (Real.exp (-1)) *
            (if x 1 = (fun _ => false) then 1 else ENNReal.ofReal (Real.exp (-1))))) *
        (if x 2 ∈ B then 1 else 0) *
        (familyOnset 2 (x 2) : Measure ℝ≥0∞) (Ioi (ENNReal.ofReal t)) := by
    simp only [historyLaw, family_phenotypes, ← Measure.sum_fintype,
      Measure.sum_apply_of_countable, tsum_fintype, smul_apply, smul_eq_mul, Measure.prod_prod]
    apply Finset.sum_congr rfl
    intro x _
    rw [Measure.dirac_apply' _ (Set.to_countable B).measurableSet]
    by_cases hx : x 2 ∈ B <;> simp [hx, mul_assoc]
  have hu : unaffected t = univ ×ˢ Ioi (ENNReal.ofReal t) := by
    ext z
    simp [unaffected]
  have hc : unaffected t ∩ {z | z.1 ≠ (fun _ => false)} =
      {g | g ≠ (fun _ => false)} ×ˢ Ioi (ENNReal.ofReal t) := by
    ext z
    simp [unaffected, and_comm]
  have he : (exponentialOnset : Measure ℝ≥0∞) (Ioi (ENNReal.ofReal t)) =
      ENNReal.ofReal (Real.exp (-t)) := by
    simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using exponential_tail t ht
  have hn : (neverOnset : Measure ℝ≥0∞) (Ioi (ENNReal.ofReal t)) = 1 := by
    simp [neverOnset]
  have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4 : ℝ) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  have h16 : (16 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 16 : ℝ) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  constructor
  · rw [hu, heval, sum_family]
    norm_num [sum_genotypes, trioPrior, observedHistory, genotypeEvidence,
      Fin.prod_univ_succ, transmission, Fin.sum_univ_two, funext_iff,
      Fin.forall_fin_two, familyOnset, he, hn]
    simp only [h4, h16]
    simp (disch := positivity) only [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
    congr 1
    ring
  · rw [hc, heval, sum_family]
    norm_num [sum_genotypes, trioPrior, observedHistory, genotypeEvidence,
      Fin.prod_univ_succ, transmission, Fin.sum_univ_two, funext_iff,
      Fin.forall_fin_two, familyOnset, he, hn]
    simp only [h4, h16]
    simp (disch := positivity) only [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
    congr 1
    ring
private lemma prior_carrier :
    trioPrior.toMeasure.real {x | x 2 ≠ (fun _ => false)} = 3 / 4 := by
  classical
  have hp : trioPrior.toMeasure {x | x 2 ≠ (fun _ => false)} =
      ENNReal.ofReal (3 / 4 : ℝ) := by
    rw [PMF.toMeasure_apply_fintype, sum_family]
    norm_num [sum_genotypes, trioPrior, Set.indicator_apply, transmission,
      Fin.sum_univ_two, funext_iff, Fin.forall_fin_two]
    have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4 : ℝ) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    have h16 : (16 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 16 : ℝ) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    simp only [h4, h16]
    norm_num [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
  rw [Measure.real, hp]
  norm_num
private lemma family_carrier (t : ℝ) (ht : 0 ≤ t) :
    carrierProbability (cond (historyLaw 2 trioPrior familyOnset familyDensity observedHistory)
      (unaffected t)) = 2 * Real.exp (-1) * Real.exp (-t) /
        (1 + Real.exp (-1) + 2 * Real.exp (-1) * Real.exp (-t)) := by
  have hs : MeasurableSet (unaffected t) := measurableSet_Ioi.preimage measurable_snd
  rw [carrierProbability, Measure.real,
    cond_apply hs,
    (family_tails t ht).1, (family_tails t ht).2, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  field_simp [ne_of_gt (Real.exp_pos (-1)), ne_of_gt (show 0 < 1 + Real.exp (-1) + 2 * Real.exp (-1) * Real.exp (-t) by positivity)]
  norm_num
private lemma family_likelihood :
    0 < (historyLaw 2 trioPrior familyOnset familyDensity observedHistory).real
      (unaffected 1) := by
  rw [Measure.real, (family_tails 1 (by norm_num)).1,
    ENNReal.toReal_ofReal (by positivity)]
  positivity
private theorem concrete_posterior :
    let μ := historyLaw 2 trioPrior familyOnset familyDensity observedHistory
    let Q := cond μ (unaffected 1)
    let π := carrierProbability Q
    let S := survival (Q.map Prod.snd)
    let w := fun t => carrierProbability (cond Q (unaffected t))
    trioPrior.toMeasure.real {x | x 2 ≠ (fun _ => false)} = 3 / 4 ∧
      carrierProbability (cond μ (unaffected 0)) =
        2 * Real.exp (-1) / (1 + 3 * Real.exp (-1)) ∧
      π = 2 * Real.exp (-1) ^ 2 /
        (1 + Real.exp (-1) + 2 * Real.exp (-1) ^ 2) ∧
      carrierProbability (cond μ (unaffected 0)) < 1 / 2 ∧ π < 3 / 4 ∧
      S 2 = (1 + Real.exp (-1) + 2 * Real.exp (-1) * Real.exp (-2)) /
        (1 + Real.exp (-1) + 2 * Real.exp (-1) ^ 2) ∧
      w 1 = π ∧ w 2 = 2 * Real.exp (-1) * Real.exp (-2) /
        (1 + Real.exp (-1) + 2 * Real.exp (-1) * Real.exp (-2)) ∧ w 2 < w 1 ∧
      ∃ hazard, HasHazardFrom S hazard 1 ∧ hazard 2 = w 2 ∧
        AntitoneOn w {t | 1 ≤ t ∧ 0 < S t} := by
  classical
  dsimp only
  let μ := historyLaw 2 trioPrior familyOnset familyDensity observedHistory
  let Q := cond μ (unaffected 1)
  let S := survival (Q.map Prod.snd)
  let w := fun t => carrierProbability (cond Q (unaffected t))
  have hπ : carrierProbability Q = 2 * Real.exp (-1) ^ 2 /
      (1 + Real.exp (-1) + 2 * Real.exp (-1) ^ 2) :=
    by simpa [pow_two, mul_assoc] using family_carrier 1 (by norm_num)
  have hbase : carrierProbability (cond μ (unaffected 0)) =
        2 * Real.exp (-1) / (1 + 3 * Real.exp (-1)) := by
    have h := family_carrier 0 (by norm_num)
    norm_num at h
    convert h using 1; ring
  have hbase_lt : carrierProbability (cond μ (unaffected 0)) < 1 / 2 := by
    rw [hbase]
    apply (div_lt_iff₀ (by positivity)).mpr
    have hr : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    linarith
  have hlt : carrierProbability Q < 3 / 4 := by
    rw [hπ]
    have hr : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [Real.exp_pos (-1)]
  rcases posterior_survival_hazard trioPedigree 2 (fun _ => founderPrior)
    trioPrior trio_genotype familyOnset familyDensity observedHistory family_density
    neverOnset exponentialOnset (by intro g; simp [familyOnset])
    1 (by norm_num) (fun _ => 0) (fun _ => 1)
    (by rw [never_survival]; norm_num)
    (by rw [exponential_survival 1 (by norm_num)]; positivity)
    never_hazard exponential_hazard family_likelihood with
    ⟨hbound, hmix, hazard, hh, hf, hw, hm, ha⟩
  have hS : S 2 = (1 + Real.exp (-1) + 2 * Real.exp (-1) * Real.exp (-2)) /
        (1 + Real.exp (-1) + 2 * Real.exp (-1) ^ 2) := by
    have h := hmix 2 (by norm_num)
    change S 2 = _ at h
    rw [never_survival, never_survival, exponential_survival 2 (by norm_num),
      exponential_survival 1 (by norm_num), hπ] at h
    rw [h]
    field_simp [ne_of_gt (Real.exp_pos (-1)),
      ne_of_gt (show 0 < 1 + Real.exp (-1) + 2 * Real.exp (-1) ^ 2 by positivity)]
    ring
  have hpos : 0 < S 2 := by rw [hS]; positivity
  have hs1 : S 1 = 1 := by
    have hs := hmix 1 le_rfl
    change S 1 = _ at hs
    rw [never_survival, exponential_survival 1 (by norm_num)] at hs
    simp only [div_self (ne_of_gt (Real.exp_pos (-1))), div_one, mul_one] at hs
    linarith
  have hw₁ : w 1 = carrierProbability Q := by
    have h := hw 1 le_rfl (by change 0 < S 1; rw [hs1]; norm_num)
    change w 1 = carrierProbability Q * _ / S 1 at h
    rw [hs1, exponential_survival 1 (by norm_num)] at h
    simpa using h
  have hw₂ : w 2 = 2 * Real.exp (-1) * Real.exp (-2) /
        (1 + Real.exp (-1) + 2 * Real.exp (-1) * Real.exp (-2)) := by
    have h := hw 2 (by norm_num) hpos
    change w 2 = carrierProbability Q * _ / S 2 at h
    rw [hπ, exponential_survival 2 (by norm_num), exponential_survival 1 (by norm_num),
      hS] at h
    rw [h]
    field_simp [ne_of_gt (Real.exp_pos (-1)),
      ne_of_gt (show 0 < 1 + Real.exp (-1) + 2 * Real.exp (-1) ^ 2 by positivity),
      ne_of_gt (show 0 < 1 + Real.exp (-1) + 2 * Real.exp (-1) * Real.exp (-2) by positivity)]
  have hwlt : w 2 < w 1 := by
    rw [hw₂, hw₁, hπ]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have he := Real.exp_lt_exp.mpr (show (-2 : ℝ) < -1 by norm_num)
    have hr := Real.exp_pos (-1)
    nlinarith [mul_pos hr (sub_pos.mpr he)]
  refine ⟨prior_carrier, hbase, hπ, hbase_lt, hlt, hS, hw₁, hw₂, hwlt, hazard, hh, ?_, ?_⟩
  · simpa [w, S, Q, μ] using hm 2 (by norm_num) hpos
  · exact ha (by intro t ht; norm_num)
end DomainsTest.Biology.StatisticalGenetics.PosteriorSurvivalHazard
