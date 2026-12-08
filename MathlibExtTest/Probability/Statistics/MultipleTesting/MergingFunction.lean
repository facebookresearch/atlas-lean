/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.MergingFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathlibExt.Probability.Statistics.MultipleTesting
open scoped unitInterval

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.MergingFunction

/-- The identity of `[0, 1]`, a random variable on `[0, 1]` with Lebesgue measure, is uniform on
`[0, 1]`. -/
theorem hasLaw_coe : HasLaw (fun ω : I => (ω : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) volume :=
  ⟨measurable_subtype_coe.aemeasurable, unitInterval.measurePreserving_coe.map_eq⟩

/-- Under Lebesgue measure on `[0, 1]`, the event `ω ≤ c` has probability `c` for
`c ∈ [0, 1]`. -/
theorem volume_coe_le (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    (volume : Measure I) {ω | (ω : ℝ) ≤ c} = ENNReal.ofReal c := by
  have h : {ω : I | (ω : ℝ) ≤ c} = Iic ⟨c, hc⟩ := by
    ext ω
    simp [← Subtype.coe_le_coe]
  rw [h, unitInterval.volume_Iic]

/-- A constant `c < 1` is not a merging function, for any `K`: with every `U k` the identity of
`[0, 1]`, the event `c ≤ (c + 1) / 2` has probability `1`. -/
theorem not_isMergingFunction_const (K : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ¬IsMergingFunction fun _ : Fin K → I => c := by
  intro h
  have h1 : (volume : Measure I) {ω | c ≤ (c + 1) / 2} ≤ ENNReal.ofReal ((c + 1) / 2) :=
    h.2.2.2 I volume (fun _ ω => ω) (fun _ => hasLaw_coe) ((c + 1) / 2)
      ⟨by linarith, by linarith⟩
  have huniv : {ω : I | c ≤ (c + 1) / 2} = univ := eq_univ_of_forall fun _ => by
    change c ≤ (c + 1) / 2
    linarith
  rw [huniv, measure_univ, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by linarith)] at h1
  linarith

/-- The constant `1` is a merging function, for every `K`. -/
example (K : ℕ) : IsMergingFunction fun _ : Fin K → I => (1 : ℝ) := by
  refine ⟨monotone_const, measurable_const, fun _ => zero_le_one, fun Ω _ μ _ U _ t ht => ?_⟩
  rcases ht.2.eq_or_lt with rfl | ht1
  · simp
  · have h : {ω : Ω | (1 : ℝ) ≤ t} = ∅ := eq_empty_of_forall_notMem fun _ h => (not_le.2 ht1) h
    simp [h]

/-- The Bonferroni function needs `K ≥ 1`: for `K = 0` it is the constant `0`. -/
example : ¬IsMergingFunction fun p : Fin 0 → I => ((0 : ℕ) : ℝ) * ⨅ k, (p k : ℝ) := by
  simpa using not_isMergingFunction_const 0 le_rfl zero_lt_one

/-- Bonferroni merging of three arbitrarily dependent p-variables with values in `[0, 1]`. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : Fin 3 → Ω → I) (hPm : ∀ k, AEMeasurable (P k) μ)
    (hP : ∀ k, IsValidPValue μ fun ω => (P k ω : ℝ)) :
    IsValidPValue μ fun ω => ((3 : ℕ) : ℝ) * ⨅ k, (P k ω : ℝ) :=
  (isMergingFunction_bonferroni (by norm_num)).isValidPValue_comp hPm hP

/-- Two layers (Vovk and Wang 2020, Section 6.3): the Bonferroni merge of two Bonferroni merges
of p-variables with values in `[0, 1]`. The inner merges take values in `[0, 2]`, so they are
replaced by `1` where they exceed `1` before the outer merge. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : Fin 2 → Fin 2 → Ω → I) (hPm : ∀ i k, AEMeasurable (P i k) μ)
    (hP : ∀ i k, IsValidPValue μ fun ω => (P i k ω : ℝ)) :
    IsValidPValue μ fun ω => ((2 : ℕ) : ℝ) *
      ⨅ i, (projIcc 0 1 zero_le_one (((2 : ℕ) : ℝ) * ⨅ k, (P i k ω : ℝ)) : ℝ) := by
  have hF := isMergingFunction_bonferroni (K := 2) (by norm_num)
  exact hF.isValidPValue_comp_projIcc
    (fun i => hF.measurable.comp_aemeasurable (AEMeasurable.of_eval (hPm i)))
    fun i => hF.isValidPValue_comp (hPm i) (hP i)

/-- For `K = 1` the identity `p ↦ p_1` is a precise merging function. -/
example : IsPreciseMergingFunction fun p : Fin 1 → I => (p 0 : ℝ) := by
  have hmerge : IsMergingFunction fun p : Fin 1 → I => (p 0 : ℝ) :=
    ⟨fun p q h => h 0, measurable_subtype_coe.comp (measurable_pi_apply 0), fun p => (p 0).2.1,
      fun Ω _ μ _ U hU => isValidPValue_of_hasLaw_uniform (hU 0)⟩
  refine ⟨hmerge, fun ε hε =>
    le_antisymm ((isMergingFunction_iff_mergingSup_le.1 hmerge).2.2.2 ε hε) ?_⟩
  rw [← volume_coe_le ε ⟨hε.1.le, hε.2.le⟩]
  unfold mergingSup
  exact le_iSup_of_le I <| le_iSup_of_le inferInstance <| le_iSup_of_le volume <|
    le_iSup_of_le inferInstance <| le_iSup_of_le (fun _ ω => ω) <|
      le_iSup_of_le (fun _ => hasLaw_coe) le_rfl

/-- The maximum `p ↦ max(p_1, …, p_K)`. -/
noncomputable def maxFn (K : ℕ) (p : Fin K → I) : ℝ :=
  ⨆ k, (p k : ℝ)

/-- For `K ≥ 1` the maximum is a merging function: it is at least `p_1`. -/
theorem isMergingFunction_maxFn {K : ℕ} (hK : K ≠ 0) : IsMergingFunction (maxFn K) := by
  have : Nonempty (Fin K) := ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩
  refine ⟨fun p q h => ciSup_mono (Finite.bddAbove_range _) fun k => h k,
    Measurable.iSup fun k => measurable_subtype_coe.comp (measurable_pi_apply k),
    fun p => le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, Nat.pos_of_ne_zero hK⟩ (p _).2.1,
    fun Ω _ μ _ U hU => ?_⟩
  exact (isValidPValue_of_hasLaw_uniform (hU ⟨0, Nat.pos_of_ne_zero hK⟩)).mono_ae
    (ae_of_all _ fun ω => le_ciSup (Finite.bddAbove_range (fun k => (U k ω : ℝ))) _)

/-- For `K ≥ 1` and `a ∈ (0, 1)`, `a · max` is not a merging function: with every `U k` the same
uniform variable, `ℙ(a · max_k U_k ≤ a / 2) = 1 / 2 > a / 2`. -/
theorem not_isMergingFunction_mul_maxFn {K : ℕ} (hK : K ≠ 0) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) : ¬IsMergingFunction fun p => a * maxFn K p := by
  have : Nonempty (Fin K) := ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩
  intro h
  have h1 : (volume : Measure I) {ω | a * maxFn K (fun _ => ω) ≤ a / 2} ≤ ENNReal.ofReal (a / 2) :=
    h.2.2.2 I volume (fun _ ω => ω) (fun _ => hasLaw_coe) (a / 2)
      ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hset : {ω : I | a * maxFn K (fun _ => ω) ≤ a / 2} = {ω : I | (ω : ℝ) ≤ 1 / 2} := by
    ext ω
    simp only [maxFn, ciSup_const, mem_ofPred_eq]
    constructor
    · intro hω
      nlinarith [ha.1]
    · intro hω
      nlinarith [ha.1]
  rw [hset, volume_coe_le (1 / 2) ⟨by norm_num, by norm_num⟩,
    ENNReal.ofReal_le_ofReal_iff (by linarith [ha.1])] at h1
  linarith [ha.2]

/-- The maximum family `(max)_{K ≥ 2}` is asymptotically precise. -/
example : IsAsymptoticallyPreciseFamily maxFn :=
  ⟨fun K hK => isMergingFunction_maxFn (by omega), fun a ha =>
    Filter.eventually_atTop.2 ⟨1, fun K hK => not_isMergingFunction_mul_maxFn (by omega) ha⟩⟩

/-- Twice the maximum is a family of merging functions that is not asymptotically precise: half
of it is the maximum, a merging function for every `K ≥ 1`. -/
example : ¬IsAsymptoticallyPreciseFamily fun K p => 2 * maxFn K p := by
  rintro ⟨-, h⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h (1 / 2) ⟨by norm_num, by norm_num⟩)
  refine hN (max N 1) (le_max_left _ _) ?_
  convert isMergingFunction_maxFn (K := max N 1) (by omega) using 1
  funext p
  ring

end MathlibExtTest.Probability.Statistics.MultipleTesting.MergingFunction
