/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MinimalCTMCConstruction
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Explosion and absorption for the constructed countable chain

For the pure-birth chain with rates $2^k$, calculate the expected explosion time from the
constructed input law. Markov's inequality then gives a strictly subprobability row on the
ordinary states at time four. Compare with a zero-rate state, which never leaves its first hold.
-/

namespace MathlibExtTest.Probability.MinimalCTMCConstruction

open ProbabilityTheory MeasureTheory Set
open scoped ENNReal NNReal

private abbrev Ω := (ℕ → ℕ) × (ℕ → ℝ≥0∞)
private noncomputable abbrev start : ProbabilityMeasure ℕ := ⟨Measure.dirac 0, inferInstance⟩
private def rate (k : ℕ) : ℝ≥0 := 2 ^ k
private def Q (i j : ℕ) : ℝ := if i = j then -(rate i : ℝ) else if j = i + 1 then rate i else 0

private lemma jump_up (i : ℕ) : minimalCTMCJumpProbability Q rate i (i + 1) = 1 := by
  simp [minimalCTMCJumpProbability, Q, rate]

private lemma state_path {μ : Measure Ω} (h : HasMinimalCTMCInputLaw Q rate start μ) :
    μ.map Prod.fst = Measure.dirac id := by
  let := h.1
  have hi (n : ℕ) : ∀ᵐ w ∂μ, ∀ k : Fin (n + 1), w.1 k = (k : ℕ) := by
    have m : MeasurableSet {w : Ω | ∀ k : Fin (n + 1), w.1 k = (k : ℕ)} := by
      simp only [ofPred_forall]; apply MeasurableSet.iInter; intro k
      exact measurableSet_eq_fun (by fun_prop) measurable_const
    apply (ae_iff_prob_eq_one (measurableSet_setOfPred.mp m)).mpr
    have e := h.2.1 n (fun k ↦ (k : ℕ)); simpa [start, jump_up] using e
  have all := ae_all_iff.mpr hi
  have eq : (Prod.fst : Ω → ℕ → ℕ) =ᵐ[μ] fun _ ↦ id := by
    filter_upwards [all] with w hw; funext n; exact hw n (Fin.last n)
  rw [Measure.map_congr eq]; simp

private lemma clock_law {μ : Measure Ω} (h : HasMinimalCTMCInputLaw Q rate start μ) (n : ℕ) :
    μ.map (fun w ↦ w.2 n) = minimalCTMCHoldingMeasure (rate n) := by
  classical
  let := h.1
  ext B hB
  let box (k : Fin (n + 1)) := if k = Fin.last n then B else univ
  have mb (k : Fin (n + 1)) : MeasurableSet (box k) := by
    unfold box
    split_ifs <;> simp_all
  have e := h.2.2 (n + 1) box mb univ MeasurableSet.univ
  have eq : {w : Ω | w.1 ∈ (univ : Set (ℕ → ℕ)) ∧ ∀ k : Fin (n + 1), w.2 k ∈ box k} =
    {w | w.2 n ∈ B} := by
    ext w; simp only [mem_ofPred_eq, mem_univ, true_and]; constructor
    · intro hw; simpa [box] using hw (Fin.last n)
    · intro hw k; by_cases hk : k = Fin.last n <;> simp_all [box]
  rw [eq, state_path h, setLIntegral_univ, lintegral_dirac'] at e
  · rw [Measure.map_apply (by fun_prop) hB]; change μ {w | w.2 n ∈ B} = _; rw [e]
    rw [Finset.prod_eq_single (Fin.last n)]
    · simp [box]
    · intro k _ hk
      let := isProbabilityMeasure_expMeasure (show 0 < (2 : ℝ) ^ (k : ℕ) by positivity)
      simp [box, hk, minimalCTMCHoldingMeasure, rate,
        Measure.map_apply ENNReal.measurable_ofReal MeasurableSet.univ]
    · simp
  · apply Finset.measurable_prod
    intro k _
    exact (Measurable.of_discrete (f := fun i : ℕ ↦
      minimalCTMCHoldingMeasure (rate i) (box k))).comp (measurable_pi_apply _)

private lemma mean_clock {μ : Measure Ω} (h : HasMinimalCTMCInputLaw Q rate start μ) (n : ℕ) :
    ∫⁻ w, w.2 n ∂μ = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  have hr : 0 < (rate n : ℝ) := by simp [rate]
  have idint : Integrable (fun x : ℝ ↦ x) (expMeasure (rate n : ℝ)) := integrable_id_expMeasure hr
  change (∫⁻ w, id (w.2 n) ∂μ) = _
  rw [← lintegral_map (f := id) measurable_id (show Measurable (fun w : Ω ↦ w.2 n) by fun_prop),
    clock_law h,
    minimalCTMCHoldingMeasure, ite_eq_right (by simp [rate]),
      lintegral_map measurable_id ENNReal.measurable_ofReal]
  simp only [id_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal idint (ae_nonneg_gammaMeasure _ _),
    integral_id_expMeasure hr, ENNReal.ofReal_inv_of_pos hr]
  simp [rate, ENNReal.ofReal_pow, ENNReal.inv_pow]

example : ∃ (ν : Measure Ω) (P : ℝ≥0 → Kernel (ℕ ⊕ Unit) (ℕ ⊕ Unit)),
    HasMinimalCTMCInputLaw Q rate start ν ∧ (∫⁻ w, minimalCTMCExplosionTime w ∂ν) = 2 ∧
    (∀ᵐ w ∂ν, minimalCTMCExplosionTime w < ∞) ∧
    (∑' j : ℕ, P 4 (Sum.inl 0) {Sum.inl j}) ≤ 1 / 2 := by
  classical
  have nonneg (i j : ℕ) (ne : i ≠ j) : 0 ≤ Q i j := by
    simp [Q, ne]
    split_ifs <;> positivity
  have sumQ (i : ℕ) : HasSum (fun j ↦ if j = i then 0 else Q i j) (rate i : ℝ) := by
    apply (hasSum_ite_eq (i + 1) (rate i : ℝ)).congr_fun; intro j; by_cases e : j = i
    · subst j; simp
    · simp [Q, e, Ne.symm e]
  obtain ⟨μ, P, hI, _, _, _, _, _, _, hr, _, _⟩ := exists_minimalCTMC Q rate nonneg (by simp [Q])
    (by intro i; convert sumQ i using 1; funext j; by_cases e : j = i <;> simp [e])
  let ν := μ start
  have h : HasMinimalCTMCInputLaw Q rate start ν := (hI start).1
  have bounds (w : Ω) : minimalCTMCExplosionTime w = ∑' n, w.2 n := ENNReal.tsum_eq_iSup_nat.symm
  have mean : (∫⁻ w, minimalCTMCExplosionTime w ∂ν) = 2 := by
    simp_rw [bounds]
    rw [lintegral_tsum (fun n ↦ (show Measurable (fun w : Ω ↦ w.2 n) by fun_prop).aemeasurable)]
    simp_rw [mean_clock h]; rw [ENNReal.tsum_geometric]; norm_num
  have md : Measurable (minimalCTMCExplosionTime (I := ℕ)) := by
    unfold minimalCTMCExplosionTime minimalCTMCJumpTime
    fun_prop
  refine ⟨ν, P, h, mean, ae_lt_top md (by rw [mean]; norm_num), ?_⟩
  rw [hr]; change ν {w | (4 : ℝ≥0∞) < minimalCTMCExplosionTime w} ≤ _
  refine (measure_mono (s := {w : Ω | (4 : ℝ≥0∞) < minimalCTMCExplosionTime w}) (t :=
    {w : Ω | (4 : ℝ≥0∞) ≤ minimalCTMCExplosionTime w}) (fun w h ↦
    (show (4 : ℝ≥0∞) < minimalCTMCExplosionTime w from h).le)).trans ?_
  have hb := meas_ge_le_lintegral_div (μ := ν) md.aemeasurable (ε := 4) (by norm_num) (by norm_num)
  rw [mean] at hb; refine hb.trans_eq ?_
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div]

-- An absorbing row has an infinite first hold, even when other initial laws are allowed.
example : ∃ P : ℝ≥0 → Kernel (Bool ⊕ Unit) (Bool ⊕ Unit),
    ∀ i t, P t (Sum.inl i) = Measure.dirac (Sum.inl i) := by
  classical
  let q : Bool → ℝ≥0 := fun _ ↦ 0
  let G : Bool → Bool → ℝ := fun _ _ ↦ 0
  obtain ⟨μ, P, inputs, _, paths, _, _, rows, _, _, _, _⟩ := exists_minimalCTMC G q
    (by simp [G]) (by simp [G, q]) (by simp [G, q])
  refine ⟨P, fun i t ↦ ?_⟩; rw [rows]
  let ρ : ProbabilityMeasure Bool := ⟨Measure.dirac i, inferInstance⟩
  have law := (inputs ρ).1; let := law.1
  have init := law.2.1 0 (fun _ ↦ i)
  have full : μ ρ {w | w.1 0 = i} = 1 := by simpa [ρ, Fin.forall_fin_one] using init
  have ini : ∀ᵐ w ∂μ ρ, w.1 0 = i := (ae_iff_prob_eq_one (measurableSet_setOfPred.mp
    (measurableSet_eq_fun (by fun_prop) measurable_const))).mpr full
  have eq : (fun w ↦ minimalCTMCPath w t) =ᵐ[μ ρ] fun _ ↦ Sum.inl i := by
    filter_upwards [ini, paths ρ] with w wi hw
    have first := hw.2.2.1 0 0 (by simp [minimalCTMCJumpTime])
      (by simpa [minimalCTMCJumpTime] using hw.1 0)
    have frozen := hw.2.2.2.2.2.2 i 0 t rfl (first.trans (congrArg Sum.inl wi))
    simpa using frozen
  change (μ ρ).map _ = _; rw [Measure.map_congr eq]; simp

end MathlibExtTest.Probability.MinimalCTMCConstruction
