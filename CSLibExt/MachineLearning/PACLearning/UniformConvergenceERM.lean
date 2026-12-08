/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.UniformConvergence
public import CSLibExt.MachineLearning.PACLearning.RiskERMBridge
public import CSLibExt.MachineLearning.PACLearning.AgnosticPAC

/-! # Uniform convergence implies ERM learnability

For a hypothesis class with the uniform convergence property, an empirical
risk minimization learner agnostic PAC learns the class (Shalev-Shwartz and
Ben-David, *Understanding Machine Learning*, Definition 4.1, Lemma 4.2,
Definition 4.3, Corollary 4.4): for general nonnegative loss the guarantee is
conditional on an everywhere-ERM learner existing, while for zero-one loss
such a learner exists for every nonempty class. The empty-class learnability
case does not go through ERM. The definitions half (`IsRepresentative`,
`IsUniformConvergenceBound`, `HasUniformConvergence`) is reused from
`CSLibExt.MachineLearning.PACLearning.UniformConvergence`.

The uniform convergence hypothesis is always on the subtype loss over the class,
since `IsUniformConvergenceBound` takes the hypothesis space as a type;
representativeness is therefore only over the class, never over all classifiers.

## The halved-accuracy convention

Representativeness is assumed at half the target accuracy `ε / 2`, and the
factor two is spent in the ERM decomposition: an empirical risk minimizer is
within twice the uniform deviation of every class member, so `2 * (ε / 2) = ε`.

## Main statements

- `risk_le_add_of_isRepresentative_isERM`: on an `ε / 2`-representative sample,
  an ERM output has risk at most the risk of every class member plus `ε`.
- `risk_le_approximationError_add_of_isRepresentative_isERM`: the infimum form,
  with no minimizer assumed.
- `measure_nonRepresentative_le_of_isUniformConvergenceBound`: the product law
  of the non-representative event is at most the confidence.
- `erm_failure_measure_le_of_isUniformConvergenceBound_zeroOneLoss`: the
  per-learner zero-one failure bound.
- `isPACLearnerFor_of_isUniformConvergenceBound_zeroOneLoss`: the zero-one
  fixed-size corollary.
- `exists_isERM_zeroOneLoss`, `exists_isERMLearner_zeroOneLoss`: zero-one ERM
  existence for every nonempty class and every nonempty sample.
- `isPACLearnable_of_hasUniformConvergence_zeroOneLoss`: the learnability form.
- `sampleComplexity_le_max_one_of_isUniformConvergenceBound`: the
  sample-complexity form.
- `erm_failure_bound_of_isUniformConvergenceBound`: the per-learner
  general-loss bound.
- `isAgnosticPACLearnerFor_of_isUniformConvergenceBound`: the general-loss
  corollary.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory
open CSLibExt.MachineLearning.GeneralizationBounds (risk approximationError)
open scoped ENNReal NNReal

/-- **Deterministic ERM bound, pointwise form.** On an `ε / 2`-representative
sample, the risk of an empirical risk minimizer over the class is at most the
risk of every class member plus `ε`. The factor two is spent in the ERM
decomposition, which bounds the excess risk by twice the uniform deviation
(`risk_le_add_two_mul_of_forall_abs_sub_le`).

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning*,
Lemma 4.2. -/
theorem risk_le_add_of_isRepresentative_isERM {H Z : Type*} [MeasurableSpace Z]
    {m : ℕ} [NeZero m] (L : H → Z → ℝ) (C : Set H) (D : Measure Z)
    [IsProbabilityMeasure D] (S : Fin m → Z) (ε : ℝ) (ĥ : H)
    (hrep : IsRepresentative (fun h : ↥C => L h) D S (ε / 2))
    (herm : IsERM L C S ĥ) :
    ∀ h ∈ C, risk L D ĥ ≤ risk L D h + ε := by
  have hmin : ∀ c : ↥C,
      CSLibExt.MachineLearning.GeneralizationBounds.empiricalRisk
        (fun h : ↥C => L h) S ⟨ĥ, herm.1⟩ ≤
        CSLibExt.MachineLearning.GeneralizationBounds.empiricalRisk
          (fun h : ↥C => L h) S c := by
    intro c
    exact herm.2 _ c.property
  have hdev : ∀ c : ↥C,
      |CSLibExt.MachineLearning.GeneralizationBounds.empiricalRisk
          (fun h : ↥C => L h) S c - risk (fun h : ↥C => L h) D c| ≤
        ε / 2 := by
    intro c
    exact (hrep c).2
  intro h hh
  have hmain :=
    CSLibExt.MachineLearning.GeneralizationBounds.risk_le_add_two_mul_of_forall_abs_sub_le
      (R := fun c : ↥C => risk (fun h : ↥C => L h) D c)
      (Rhat := fun c : ↥C =>
        CSLibExt.MachineLearning.GeneralizationBounds.empiricalRisk
          (fun h : ↥C => L h) S c)
      (fhat := ⟨ĥ, herm.1⟩) (s := ε / 2) hmin hdev ⟨h, hh⟩
  have h2 : (2 : ℝ) * (ε / 2) = ε := by ring
  rw [h2] at hmain
  exact hmain

/-- **Deterministic ERM bound, infimum form.** On an `ε / 2`-representative
sample, the risk of an empirical risk minimizer over the class is at most the
infimum class risk plus `ε`. No population minimizer is assumed: there is no
attainment hypothesis, and class nonemptiness comes from the ERM output itself,
which lies in the class.

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning*,
proof of Lemma 4.2. -/
theorem risk_le_approximationError_add_of_isRepresentative_isERM {H Z : Type*}
    [MeasurableSpace Z] {m : ℕ} [NeZero m] (L : H → Z → ℝ) (C : Set H)
    (D : Measure Z) [IsProbabilityMeasure D] (S : Fin m → Z) (ε : ℝ) (ĥ : H)
    (hrep : IsRepresentative (fun h : ↥C => L h) D S (ε / 2))
    (herm : IsERM L C S ĥ) :
    risk L D ĥ ≤ approximationError L D C + ε := by
  have hpt := risk_le_add_of_isRepresentative_isERM L C D S ε ĥ hrep herm
  have himg : (risk L D '' C).Nonempty := ⟨risk L D ĥ, ĥ, herm.1, rfl⟩
  have hlb : ∀ r ∈ risk L D '' C, risk L D ĥ - ε ≤ r := by
    rintro r ⟨h, hh, rfl⟩
    have hle := hpt h hh
    linarith
  have hle : risk L D ĥ - ε ≤ sInf (risk L D '' C) := le_csInf himg hlb
  change risk L D ĥ ≤ sInf (risk L D '' C) + ε
  linarith

/-- **Probability step.** Under a uniform convergence bound, at any positive
sample size above the bound the product law of the non-representative event is
at most the confidence `δ`. Measurability of the representative event comes from
the bound itself, so no countability or separate measurability hypothesis is
needed.

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning*,
Definition 4.3. -/
theorem measure_nonRepresentative_le_of_isUniformConvergenceBound {H Z : Type*}
    [MeasurableSpace Z] (L : H → Z → ℝ) (N : ℝ → ℝ → ℕ) {ε δ : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1) (D : Measure Z)
    [IsProbabilityMeasure D] {m : ℕ} [NeZero m]
    (hN : IsUniformConvergenceBound L N) (hm : N ε δ ≤ m) :
    (Measure.pi fun _ : Fin m => D)
      {S : Fin m → Z | ¬ IsRepresentative L D S ε} ≤ ENNReal.ofReal δ := by
  obtain ⟨hmeas, hbound⟩ := hN ε δ hε hδ D m hm
  have hcompl : {S : Fin m → Z | ¬ IsRepresentative L D S ε} =
      {S : Fin m → Z | IsRepresentative L D S ε}ᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub hmeas]
  have hfin : (1 : ℝ≥0∞) -
      (Measure.pi fun _ : Fin m => D)
        {S : Fin m → Z | IsRepresentative L D S ε} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hto : ((1 : ℝ≥0∞) - (Measure.pi fun _ : Fin m => D)
      {S : Fin m → Z | IsRepresentative L D S ε}).toReal =
      1 - (Measure.pi fun _ : Fin m => D).real
        {S : Fin m → Z | IsRepresentative L D S ε} := by
    rw [← prob_compl_eq_one_sub hmeas, ← measureReal_def,
      measureReal_compl hmeas, probReal_univ]
  rw [← ENNReal.ofReal_toReal hfin, hto]
  apply ENNReal.ofReal_le_ofReal
  linarith [hbound]

private theorem coe_nnreal_mem_Ioo {r : ℝ≥0}
    (hr : r ∈ Set.Ioo (0 : ℝ≥0) 1) :
    (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (r : ℝ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) < r := by exact_mod_cast hr.1
  have h1 : (r : ℝ) < 1 := by exact_mod_cast hr.2
  exact ⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩⟩

private theorem risk_zeroOneLoss_eq_toReal_error_of_integrable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (D : Measure (X × Y))
    [IsProbabilityMeasure D] (h : X → Y)
    (hint : Integrable (zeroOneLoss h) D) :
    risk zeroOneLoss D h = (error D h).toReal := by
  classical
  have hpre : {p : X × Y | h p.1 ≠ p.2} = zeroOneLoss h ⁻¹' {(1 : ℝ)} := by
    ext z
    constructor
    · intro hz
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact Set.indicator_of_mem hz _
    · intro hz
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
      by_contra hcon
      unfold zeroOneLoss at hz
      rw [Set.indicator_of_notMem hcon] at hz
      norm_num at hz
  have hnull : NullMeasurableSet {p : X × Y | h p.1 ≠ p.2} D := by
    rw [hpre]
    exact hint.aemeasurable.nullMeasurableSet_preimage
      (measurableSet_singleton 1)
  obtain ⟨t, ht, hae⟩ := hnull
  have hae' : ∀ᵐ z ∂D, z ∈ {p : X × Y | h p.1 ≠ p.2} ↔ z ∈ t := hae
  have hfg : {p : X × Y | h p.1 ≠ p.2}.indicator (fun _ => (1 : ℝ)) =ᵐ[D]
      t.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hae'] with z hz
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hz]
  have hint_eq :
      ∫ z, {p : X × Y | h p.1 ≠ p.2}.indicator (fun _ => (1 : ℝ)) z ∂D =
        ∫ z, t.indicator (fun _ => (1 : ℝ)) z ∂D :=
    integral_congr_ae hfg
  have hmeas_eq : ∫ z, t.indicator (fun _ => (1 : ℝ)) z ∂D = (D t).toReal := by
    rw [integral_indicator_const 1 ht, smul_eq_mul, mul_one, measureReal_def]
  have hDt : D t = D {p : X × Y | h p.1 ≠ p.2} := measure_congr hae.symm
  simp only [risk, zeroOneLoss, error]
  rw [hint_eq, hmeas_eq, hDt]

/-- **Zero-one per-learner failure bound.** Under a uniform convergence bound
on the subtype zero-one loss, at any positive sample size above the bound at
halved accuracy, the failure set of the given ERM learner has outer measure at
most the tolerance under the i.i.d. product law: the outer measure of the
samples on which its error exceeds the optimal error by more than `ε` is at
most `δ`. Uniform convergence makes the representative-sample event measurable,
not every subset of its complement, and the proof does not show the failure set
measurable.

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning*,
Corollary 4.4. -/
theorem erm_failure_measure_le_of_isUniformConvergenceBound_zeroOneLoss {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {m : ℕ} [NeZero m]
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) (C : ConceptClass X Y) (N : ℝ → ℝ → ℕ)
    (hN : IsUniformConvergenceBound (fun h : ↥C => zeroOneLoss (h : X → Y)) N)
    (hm : N ((ε.val : ℝ) / 2) (δ.val : ℝ) ≤ m) (A : Learner X Y m)
    (hA : IsERMLearner zeroOneLoss C A) :
    ∀ (D : Measure (X × Y)) [IsProbabilityMeasure D], D ∈ Set.univ →
      (Measure.pi (fun _ : Fin m => D))
        {S : LabeledSample X Y m |
          optimalError D C + ↑ε.val < error D (A S)} ≤ ↑δ.val := by
  have hε2 := (coe_nnreal_mem_Ioo ε.property).2
  have hδ := (coe_nnreal_mem_Ioo δ.property).1
  intro D _ _
  have hprob := measure_nonRepresentative_le_of_isUniformConvergenceBound
    (fun h : ↥C => zeroOneLoss (h : X → Y)) N hε2 hδ D hN hm
  rw [ENNReal.ofReal_coe_nnreal] at hprob
  refine le_trans (measure_mono ?_) hprob
  intro S hS hrepS
  have hpt := risk_le_add_of_isRepresentative_isERM zeroOneLoss C D S
    (ε.val : ℝ) (A S) hrepS (hA S)
  have hASmem : A S ∈ C := (hA S).1
  have hrisk_AS : risk zeroOneLoss D (A S) = (error D (A S)).toReal :=
    risk_zeroOneLoss_eq_toReal_error_of_integrable D (A S)
      (hrepS ⟨A S, hASmem⟩).1
  have hrisk_C : ∀ h ∈ C, risk zeroOneLoss D h = (error D h).toReal := by
    intro h hh
    exact risk_zeroOneLoss_eq_toReal_error_of_integrable D h
      (hrepS ⟨h, hh⟩).1
  have herr_ne : ∀ h : X → Y, error D h ≠ ⊤ :=
    fun h => ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hfin : ∀ r ∈ error D '' C, r ≠ ⊤ := by
    rintro r ⟨c, _, rfl⟩
    exact herr_ne c
  have hne_img : (ENNReal.toReal '' (error D '' C)).Nonempty :=
    ⟨_, _, ⟨_, hASmem, rfl⟩, rfl⟩
  have hle : (error D (A S)).toReal - (ε.val : ℝ) ≤
      sInf (ENNReal.toReal '' (error D '' C)) := by
    apply le_csInf hne_img
    rintro r ⟨e, ⟨c, hcC, rfl⟩, rfl⟩
    have h1 := hpt c hcC
    rw [hrisk_AS, hrisk_C c hcC] at h1
    linarith
  rw [← ENNReal.toReal_sInf _ hfin, sInf_image] at hle
  have hopt_le : optimalError D C ≤ error D (A S) := by
    unfold optimalError
    exact iInf₂_le (A S) hASmem
  have hopt_ne : optimalError D C ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans hopt_le prob_le_one)
  have hcoe : ((ε.val : ℝ≥0) : ℝ≥0∞).toReal = (ε.val : ℝ) :=
    (congrArg ENNReal.toReal (ENNReal.coe_nnreal_eq _)).trans
      (ENNReal.toReal_ofReal (NNReal.coe_nonneg _))
  have hsum : (optimalError D C + (ε.val : ℝ≥0∞)).toReal =
      (optimalError D C).toReal + (ε.val : ℝ) := by
    rw [ENNReal.toReal_add hopt_ne ENNReal.coe_ne_top, hcoe]
  have hsum_ne : optimalError D C + (ε.val : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hopt_ne, ENNReal.coe_ne_top⟩
  have herr_le : error D (A S) ≤ optimalError D C + (ε.val : ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal (herr_ne (A S)) hsum_ne).mp
    rw [hsum]
    have hle' : (error D (A S)).toReal - (ε.val : ℝ) ≤
        (optimalError D C).toReal := hle
    linarith
  exact (not_lt_of_ge herr_le) hS

/-- **Zero-one fixed-size corollary.** Under a uniform convergence bound on the
subtype zero-one loss, at any positive sample size above the bound at halved
accuracy, every ERM learner witnesses the CSLib PAC learner predicate over all
distributions. No
measurability hypothesis on disagreement sets: on a representative sample every
class member has integrable zero-one loss, which gives the risk-to-error
conversion. See `erm_failure_measure_le_of_isUniformConvergenceBound_zeroOneLoss`
for the per-learner form that names the witness.

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning*,
Corollary 4.4. -/
theorem isPACLearnerFor_of_isUniformConvergenceBound_zeroOneLoss {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {m : ℕ} [NeZero m]
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) (C : ConceptClass X Y) (N : ℝ → ℝ → ℕ)
    (hN : IsUniformConvergenceBound (fun h : ↥C => zeroOneLoss (h : X → Y)) N)
    (hm : N ((ε.val : ℝ) / 2) (δ.val : ℝ) ≤ m) (A : Learner X Y m)
    (hA : IsERMLearner zeroOneLoss C A) : IsPACLearnerFor m ε δ C Set.univ :=
  ⟨A, erm_failure_measure_le_of_isUniformConvergenceBound_zeroOneLoss ε δ C N
    hN hm A hA⟩

/-- **Zero-one ERM existence.** Every nonempty class has an empirical zero-one
risk minimizer on every nonempty sample: the empirical zero-one risk takes only
finitely many values, so no finiteness hypothesis on the class is needed. -/
theorem exists_isERM_zeroOneLoss {X Y : Type*} {m : ℕ} [NeZero m]
    {C : ConceptClass X Y} (hne : C.Nonempty) (S : LabeledSample X Y m) :
    ∃ h, IsERM zeroOneLoss C S h := by
  classical
  obtain ⟨h0, hh0⟩ := hne
  have hne_img : ((fun h => empiricalMiscount h S) '' C).Nonempty :=
    ⟨_, h0, hh0, rfl⟩
  have hmem : sInf ((fun h => empiricalMiscount h S) '' C) ∈
      (fun h => empiricalMiscount h S) '' C :=
    Nat.sInf_mem hne_img
  obtain ⟨h, hhC, hmin_eq⟩ := hmem
  refine ⟨h, hhC, fun h' hh' => ?_⟩
  have hle : empiricalMiscount h S ≤ empiricalMiscount h' S := by
    have h2 := Nat.sInf_le (s := (fun h => empiricalMiscount h S) '' C)
      ⟨h', hh', rfl⟩
    rw [← hmin_eq] at h2
    exact h2
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [empiricalRisk_zeroOneLoss_eq_miscount_div,
    empiricalRisk_zeroOneLoss_eq_miscount_div]
  gcongr

/-- **Zero-one ERM learner existence.** Every nonempty class admits an ERM
learner for the zero-one loss at every positive sample size. -/
theorem exists_isERMLearner_zeroOneLoss {X Y : Type*} {m : ℕ} [NeZero m]
    {C : ConceptClass X Y} (hne : C.Nonempty) :
    ∃ A : Learner X Y m, IsERMLearner zeroOneLoss C A := by
  have hchoice : ∀ S : LabeledSample X Y m, ∃ h, IsERM zeroOneLoss C S h :=
    fun S => exists_isERM_zeroOneLoss hne S
  choose A hA using hchoice
  exact ⟨A, hA⟩

private theorem isPACLearnerFor_of_empty {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m : ℕ} [NeZero m] (ε δ : Set.Ioo (0 : ℝ≥0) 1)
    (C : ConceptClass X Y) (hC : C = ∅) :
    IsPACLearnerFor m ε δ C Set.univ := by
  refine ⟨fun (S : LabeledSample X Y m) _ => (S 0).2, fun D _ _ => ?_⟩
  have hopt : optimalError D C = ⊤ := by
    rw [hC, optimalError, iInf_emptyset]
  have hsub : {S : LabeledSample X Y m | optimalError D C + ↑ε.val <
      error D ((fun (S : LabeledSample X Y m) _ => (S 0).2) S)} ⊆ ∅ := by
    intro S hS
    have hS' : optimalError D C + ↑ε.val <
        error D ((fun (S : LabeledSample X Y m) _ => (S 0).2) S) := hS
    rw [hopt, top_add] at hS'
    exact absurd hS' not_top_lt
  refine le_trans (measure_mono hsub) ?_
  rw [measure_empty]
  exact zero_le

private theorem isPACLearnerFor_of_isUniformConvergenceBound_nonempty {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {m : ℕ} [NeZero m]
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) (C : ConceptClass X Y) (N : ℝ → ℝ → ℕ)
    (hN : IsUniformConvergenceBound (fun h : ↥C => zeroOneLoss (h : X → Y)) N)
    (hm : N ((ε.val : ℝ) / 2) (δ.val : ℝ) ≤ m) (hne : C.Nonempty) :
    IsPACLearnerFor m ε δ C Set.univ := by
  obtain ⟨A, hA⟩ := exists_isERMLearner_zeroOneLoss (m := m) hne
  exact isPACLearnerFor_of_isUniformConvergenceBound_zeroOneLoss ε δ C N hN
    hm A hA

/-- **Learnability form.** Uniform convergence of the subtype zero-one loss
implies CSLib PAC learnability over all distributions, with no further
hypothesis: the empty class and empty codomain cases are handled inside.

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning*,
Corollary 4.4. -/
theorem isPACLearnable_of_hasUniformConvergence_zeroOneLoss {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (C : ConceptClass X Y)
    (h : HasUniformConvergence (fun h : ↥C => zeroOneLoss (h : X → Y))) :
    IsPACLearnable C Set.univ := by
  intro ε δ
  obtain ⟨N, hN⟩ := h
  by_cases hC : C.Nonempty
  · have hNe : NeZero (max 1 (N ((ε.val : ℝ) / 2) (δ.val : ℝ))) :=
      ⟨ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))⟩
    refine ⟨max 1 (N ((ε.val : ℝ) / 2) (δ.val : ℝ)), ?_⟩
    exact isPACLearnerFor_of_isUniformConvergenceBound_nonempty ε δ C N hN
      (le_max_right 1 _) hC
  · rw [Set.not_nonempty_iff_eq_empty] at hC
    exact ⟨1, isPACLearnerFor_of_empty ε δ C hC⟩

/-- **Sample-complexity form.** Under a uniform convergence bound on the subtype
zero-one loss, the CSLib sample complexity is at most the maximum of one and
the bound at halved accuracy. The maximum with one is needed because the
uniform convergence bound only covers positive sample sizes. -/
theorem sampleComplexity_le_max_one_of_isUniformConvergenceBound {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (C : ConceptClass X Y)
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) (N : ℝ → ℝ → ℕ)
    (hN : IsUniformConvergenceBound (fun h : ↥C => zeroOneLoss (h : X → Y)) N) :
    sampleComplexity IsPACLearnerFor C ε δ Set.univ ≤
      max 1 (N ((ε.val : ℝ) / 2) (δ.val : ℝ)) := by
  have hNe : NeZero (max 1 (N ((ε.val : ℝ) / 2) (δ.val : ℝ))) :=
    ⟨ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))⟩
  unfold sampleComplexity
  apply Nat.sInf_le
  change IsPACLearnerFor (max 1 (N ((ε.val : ℝ) / 2) (δ.val : ℝ))) ε δ C
    Set.univ
  by_cases hC : C.Nonempty
  · exact isPACLearnerFor_of_isUniformConvergenceBound_nonempty ε δ C N hN
      (le_max_right 1 _) hC
  · rw [Set.not_nonempty_iff_eq_empty] at hC
    exact isPACLearnerFor_of_empty ε δ C hC

/-- **General-loss per-learner bound.** Under a uniform convergence bound on the
subtype loss, with pointwise nonnegative loss on class members, the given
everywhere-ERM learner satisfies the general-loss agnostic PAC guarantee over
all distributions, at any positive sample size `m` with `N (ε / 2) δ ≤ m`:
every class member has integrable and almost-everywhere nonnegative loss, so
does the learner output on every sample, and the product law of the samples on
which the output risk exceeds the infimum class risk by more than `ε` is at
most `δ`. ERM existence stays an explicit hypothesis: uniform convergence
alone does not provide a minimizer (for hypotheses indexed by the naturals with
constant loss `1 / (n + 1)`, the empirical risk has no minimizer).
Nonnegativity is needed only for the general-loss predicate, which asserts
almost-everywhere nonnegativity of the used losses; integrability of every
class member is derived, not assumed.

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning*,
Corollary 4.4. -/
theorem erm_failure_bound_of_isUniformConvergenceBound {H Z : Type*}
    [MeasurableSpace Z] {m : ℕ} [NeZero m] (L : H → Z → ℝ) (C : Set H)
    (N : ℝ → ℝ → ℕ) (ε δ : Set.Ioo (0 : ℝ≥0) 1)
    (hN : IsUniformConvergenceBound (fun h : ↥C => L h) N)
    (hm : N ((ε.val : ℝ) / 2) (δ.val : ℝ) ≤ m)
    (hnn : ∀ h ∈ C, ∀ z, 0 ≤ L h z) (A : (Fin m → Z) → H)
    (hA : ∀ S, IsERM L C S (A S)) :
    ∀ (D : Measure Z) [IsProbabilityMeasure D], D ∈ Set.univ →
      (∀ h ∈ C, Integrable (L h) D) ∧
      (∀ h ∈ C, ∀ᵐ z ∂D, 0 ≤ L h z) ∧
      (∀ S : Fin m → Z, Integrable (L (A S)) D) ∧
      (∀ S : Fin m → Z, ∀ᵐ z ∂D, 0 ≤ L (A S) z) ∧
      (Measure.pi (fun _ : Fin m => D))
        {S : Fin m → Z |
          approximationError L D C + (ε.val : ℝ) < risk L D (A S)} ≤
        (δ.val : ℝ≥0∞) := by
  have hε2 := (coe_nnreal_mem_Ioo ε.property).2
  have hδ := (coe_nnreal_mem_Ioo δ.property).1
  have hδ1 : (δ.val : ℝ) < 1 := by exact_mod_cast δ.property.2
  intro D _ _
  obtain ⟨_, hbound⟩ := hN ((ε.val : ℝ) / 2) (δ.val : ℝ) hε2 hδ D m hm
  have hpos : (0 : ℝ) < (Measure.pi fun _ : Fin m => D).real
      {S : Fin m → Z | IsRepresentative (fun h : ↥C => L h) D S
        ((ε.val : ℝ) / 2)} := by
    linarith [hbound]
  have hne_rep : {S : Fin m → Z | IsRepresentative (fun h : ↥C => L h) D S
      ((ε.val : ℝ) / 2)}.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    rw [hcon, measureReal_def, measure_empty] at hpos
    simp at hpos
  obtain ⟨_, hS0⟩ := hne_rep
  have hint_all : ∀ h ∈ C, Integrable (L h) D := by
    intro h hh
    exact (hS0 ⟨h, hh⟩).1
  refine ⟨hint_all, ?_, ?_, ?_, ?_⟩
  · intro h hh
    exact Filter.Eventually.of_forall (hnn h hh)
  · intro S
    exact hint_all (A S) (hA S).1
  · intro S
    exact Filter.Eventually.of_forall (hnn (A S) (hA S).1)
  · have hprob := measure_nonRepresentative_le_of_isUniformConvergenceBound
      (fun h : ↥C => L h) N hε2 hδ D hN hm
    rw [ENNReal.ofReal_coe_nnreal] at hprob
    refine le_trans (measure_mono ?_) hprob
    intro S hS
    have hS' : approximationError L D C + (ε.val : ℝ) < risk L D (A S) := hS
    intro hrepS
    have hle := risk_le_approximationError_add_of_isRepresentative_isERM L C D
      S (ε.val : ℝ) (A S) hrepS (hA S)
    linarith [hS', hle]

/-- **General-loss corollary.** Under a uniform convergence bound on the subtype
loss, with pointwise nonnegative loss on class members and an everywhere-ERM
learner, at any positive sample size above the bound at halved accuracy, the
learner witnesses the general-loss agnostic PAC learner predicate over all
distributions. See `erm_failure_bound_of_isUniformConvergenceBound` for the
per-learner form that names the witness. ERM existence stays an explicit
hypothesis: uniform convergence
alone does not provide a minimizer (for hypotheses indexed by the naturals with
constant loss `1 / (n + 1)`, the empirical risk has no minimizer).
Nonnegativity is needed only for the general-loss predicate, which asserts
almost-everywhere nonnegativity of the used losses; integrability of every
class member is derived, not assumed.

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning*,
Corollary 4.4. -/
theorem isAgnosticPACLearnerFor_of_isUniformConvergenceBound {H Z : Type*}
    [MeasurableSpace Z] {m : ℕ} [NeZero m] (L : H → Z → ℝ) (C : Set H)
    (N : ℝ → ℝ → ℕ) (ε δ : Set.Ioo (0 : ℝ≥0) 1)
    (hN : IsUniformConvergenceBound (fun h : ↥C => L h) N)
    (hm : N ((ε.val : ℝ) / 2) (δ.val : ℝ) ≤ m)
    (hnn : ∀ h ∈ C, ∀ z, 0 ≤ L h z) (A : (Fin m → Z) → H)
    (hA : ∀ S, IsERM L C S (A S)) :
    IsAgnosticPACLearnerFor L m ε δ C Set.univ :=
  ⟨A, erm_failure_bound_of_isUniformConvergenceBound L C N ε δ hN hm hnn A hA⟩

end Cslib.MachineLearning.PACLearning
