/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MinimalCTMCBackwardEquation
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum

/-! # Checks of the minimal backward equation

One state jumps at rate two to an absorbing state. The first clock is genuinely random, and
all later holds are infinite. We also test the cemetery convention on a summable clock path.
-/

namespace MathlibExtTest.Probability.MinimalCTMCBackwardEquation

open ProbabilityTheory MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

private abbrev InputPath := (ℕ → Bool) × (ℕ → ℝ≥0∞)
private def Q : Bool → Bool → ℝ
  | false, false => -2
  | false, true => 2
  | true, _ => 0
private def q : Bool → ℝ≥0 | false => 2 | true => 0
private def states (i : Bool) : ℕ → Bool | 0 => i | _ + 1 => true
private def path (i : Bool) (h : ℝ≥0∞) : InputPath := (states i, fun | 0 => h | _ + 1 => ∞)
private lemma path_meas (i : Bool) : Measurable (path i) := by
  apply measurable_const.prodMk
  apply Measurable.of_eval; intro k; cases k
  · exact measurable_id
  · exact measurable_const
private noncomputable def μ (i : Bool) := (minimalCTMCHoldingMeasure (q i)).map (path i)
private instance hold_prob (i : Bool) : IsProbabilityMeasure (minimalCTMCHoldingMeasure (q i)) := by
  cases i
  · have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
    refine ⟨?_⟩
    simp [q, minimalCTMCHoldingMeasure,
      Measure.map_apply ENNReal.measurable_ofReal MeasurableSet.univ]
  · simp [q, minimalCTMCHoldingMeasure]; infer_instance
private instance input_prob (i : Bool) : IsProbabilityMeasure (μ i) :=
  ⟨by rw [μ, Measure.map_apply (path_meas i) MeasurableSet.univ]; simp⟩

private lemma jump (i j : Bool) : minimalCTMCJumpProbability Q q i j =
    if true = j then 1 else 0 := by
  cases i <;> cases j <;> norm_num [minimalCTMCJumpProbability, q, Q]

private lemma chainLaw (i : Bool) (n : ℕ) (y : Fin (n + 1) → Bool) :
    μ i {ω | ∀ k : Fin (n + 1), ω.1 k = y k} = (Measure.dirac i) {y 0} *
      ∏ k : Fin n, minimalCTMCJumpProbability Q q (y k.castSucc) (y k.succ) := by
  classical
  have meas : MeasurableSet {ω : InputPath | ∀ k : Fin (n + 1), ω.1 k = y k} := by
    simp only [ofPred_forall]; exact MeasurableSet.iInter fun k ↦
      measurableSet_eq_fun ((measurable_pi_apply k.val).comp measurable_fst) measurable_const
  rw [μ, Measure.map_apply (path_meas i) meas, Measure.dirac_apply, indicator_apply]
  simp only [mem_singleton_iff, Pi.one_apply, jump, Fintype.prod_ite_zero, Finset.prod_const_one]
  change minimalCTMCHoldingMeasure (q i) {h : ℝ≥0∞ | ∀ k : Fin (n + 1), states i k = y k} = _
  simp only [Fin.forall_fin_succ, states, Fin.val_zero, Fin.val_succ]
  by_cases hi : i = y 0 <;> by_cases h : ∀ k : Fin n, y k.succ = true <;> simp [hi, h]

private lemma clocksLaw (i : Bool) (n : ℕ) (B : Fin n → Set ℝ≥0∞) (hb : ∀ k, MeasurableSet (B k))
    (A : Set (ℕ → Bool)) (ha : MeasurableSet A) :
    μ i {ω | ω.1 ∈ A ∧ ∀ k : Fin n, ω.2 k ∈ B k} =
      ∫⁻ y in A, ∏ k : Fin n, minimalCTMCHoldingMeasure (q (y k)) (B k) ∂((μ i).map Prod.fst) := by
  classical
  have eq : (μ i).map Prod.fst = Measure.dirac (states i) := by
    rw [μ, Measure.map_map measurable_fst (path_meas i)]
    change Measure.map (fun _ : ℝ≥0∞ ↦ states i) _ = _; simp
  have ms : MeasurableSet {ω : InputPath | ω.1 ∈ A ∧ ∀ k : Fin n, ω.2 k ∈ B k} := by
    simp only [ofPred_and, ofPred_forall]; exact (ha.preimage measurable_fst).inter
      (MeasurableSet.iInter fun k ↦
        (hb k).preimage ((measurable_pi_apply k.val).comp measurable_snd))
  rw [eq, setLIntegral_dirac, μ, Measure.map_apply (path_meas i) ms]
  cases n with
  | zero => by_cases he : states i ∈ A <;> simp [path, he, preimage]
  | succ n =>
    rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, Fin.val_succ, states]
    have H (k : Fin n) : minimalCTMCHoldingMeasure (q true) (B k.succ) =
        if ∞ ∈ B k.succ then 1 else 0 :=
      by simp [q, minimalCTMCHoldingMeasure, Measure.dirac_apply' _ (hb _), indicator_apply]
    simp only [H, Fintype.prod_ite_zero, Finset.prod_const_one]
    change minimalCTMCHoldingMeasure (q i) {h : ℝ≥0∞ | states i ∈ A ∧
      ∀ k : Fin (n + 1), (path i h).2 k ∈ B k} = _
    simp only [Fin.forall_fin_succ, Fin.val_zero, Fin.val_succ, path]
    by_cases he : states i ∈ A <;> by_cases hf : ∀ k : Fin n, ∞ ∈ B k.succ <;> simp [he, hf]

private lemma inputLaw (i : Bool) : HasMinimalCTMCInputLaw Q q
    (⟨Measure.dirac i, inferInstance⟩ : ProbabilityMeasure Bool) (μ i) :=
  ⟨inferInstance, chainLaw i, clocksLaw i⟩
private lemma off_nonneg (i j : Bool) (h : i ≠ j) : 0 ≤ Q i j := by
  cases i <;> cases j <;> simp_all [Q]
private lemma diagonal (i : Bool) : (q i : ℝ) = -Q i i := by cases i <;> norm_num [q, Q]
private lemma conservative (i : Bool) : HasSum (fun j : {j : Bool // j ≠ i} ↦ Q i j) (q i : ℝ) := by
  classical
  cases i with
  | false =>
    let k : {j : Bool // j ≠ false} := ⟨true, by decide⟩
    apply (hasSum_ite_eq k (2 : ℝ)).congr_fun; intro j
    have eq : j = k := by apply Subtype.ext; cases e : j.val <;> simp_all [k, j.property]
    subst j; norm_num [k, Q]
  | true => simp [q, Q]

private noncomputable def P (i j : Bool) (t : ℝ) :=
  (μ i).real {ω | minimalCTMCPath ω t.toNNReal = Sum.inl j}

-- A sign or transpose error in the rate sum gives the wrong initial slope for one of these
-- entries. The absorbing row has zero slope at all positive times.
example : HasDerivWithinAt (P false true) 2 (Ici 0) 0 ∧
    HasDerivWithinAt (P false false) (-2) (Ici 0) 0 ∧
    ∀ t : ℝ, 0 < t → HasDerivAt (P true false) 0 t := by
  have h := minimalCTMC_backwardEquation_and_minimal Q q off_nonneg diagonal conservative μ inputLaw
  change (∀ i, P i i 0 = 1) ∧ (∀ i j, i ≠ j → P i j 0 = 0) ∧ _ at h
  have ff := h.1 false; have tt := h.1 true
  have ft := h.2.1 false true (by decide); have tf := h.2.1 true false (by decide)
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · have d := h.2.2.2.2.2.1 false true
    change HasDerivWithinAt (P false true) (∑' k, Q false k * P k true 0) _ _ at d
    simpa [tsum_fintype, Fintype.sum_bool, Q, ft, tt] using d
  · have d := h.2.2.2.2.2.1 false false
    change HasDerivWithinAt (P false false) (∑' k, Q false k * P k false 0) _ _ at d
    simpa [tsum_fintype, Fintype.sum_bool, Q, ff, tf] using d
  · have d := h.2.2.2.2.1 true false t ht
    change HasDerivAt (P true false) (∑' k, Q true k * P k false t) t at d
    simpa [Q] using d

-- The nonnegative classical two-state solution is an admissible competitor. Invoke the
-- order clause, rather than assuming uniqueness of solutions, to bound the live-state entry.
private noncomputable def candidate : Bool → Bool → ℝ → ℝ
  | false, false, t => Real.exp (-(2 * t))
  | false, true, t => 1 - Real.exp (-(2 * t))
  | true, false, _ => 0
  | true, true, _ => 1

example (t : ℝ) (ht : 0 ≤ t) : P false false t ≤ Real.exp (-(2 * t)) := by
  have D (i j : Bool) (u : ℝ) : HasDerivAt (candidate i j)
      (∑' k, Q i k * candidate k j u) u := by
    have E : HasDerivAt (fun x : ℝ ↦ Real.exp (-(2 * x)))
        (Real.exp (-(2 * u)) * (-2)) u := by
      simpa only [Pi.neg_apply, id_eq, mul_one] using (((hasDerivAt_id u).const_mul 2).neg.exp)
    cases i <;> cases j
    · change HasDerivAt (fun x : ℝ ↦ Real.exp (-(2 * x))) _ u
      simpa [candidate, Q, tsum_fintype, Fintype.sum_bool, mul_comm] using E
    · have d := (hasDerivAt_const u (1 : ℝ)).sub E
      convert d using 1 <;> first | rfl | simp [candidate, Q, tsum_fintype]; ring
    · change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) _ u
      simpa [Q] using hasDerivAt_const u (0 : ℝ)
    · change HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) _ u
      simpa [Q] using hasDerivAt_const u (1 : ℝ)
  have lower := (minimalCTMC_backwardEquation_and_minimal Q q off_nonneg diagonal
    conservative μ inputLaw).2.2.2.2.2.2
  apply lower candidate _ _ (fun _ _ _ _ ↦ (hasSum_fintype _).summable)
    (fun i j u _ ↦ D i j u) (fun i j ↦ (D i j 0).hasDerivWithinAt) false false t ht
  · intro i j u hu
    cases i <;> cases j <;> simp [candidate, Real.exp_le_one_iff, Real.exp_nonneg, hu]
  · constructor
    · intro i; cases i <;> simp [candidate]
    · intro i j ne; cases i <;> cases j <;> simp_all [candidate]

-- Compute the live-state probability directly from the clock; the comparison above is sharp.
example (t : ℝ) (ht : 0 ≤ t) : P false false t = Real.exp (-(2 * t)) := by
  classical
  have inject : Function.Injective (path false) := fun _ _ e ↦
    congrArg (fun p : InputPath ↦ p.2 0) e
  have emb := (path_meas false).measurableEmbedding inject
  have cast : (t.toNNReal : ℝ≥0∞) = ENNReal.ofReal t := rfl
  have event : path false ⁻¹' {ω | minimalCTMCPath ω t.toNNReal = Sum.inl false} =
      Ioi (ENNReal.ofReal t) := by
    ext h; change minimalCTMCPath (path false h) t.toNNReal = Sum.inl false ↔ ENNReal.ofReal t < h
    unfold minimalCTMCPath; split_ifs with he
    · have spec := Nat.find_spec he
      cases e : Nat.find he with
      | zero =>
        rw [e] at spec
        have hs : ENNReal.ofReal t < h := by simpa [minimalCTMCJumpTime, path, cast] using spec.2
        simp [path, states, hs]
      | succ k =>
        have nh : ¬ENNReal.ofReal t < h := by
          intro hh
          have z : minimalCTMCJumpTime (path false h) 0 ≤ (t.toNNReal : ℝ≥0∞) ∧
              (t.toNNReal : ℝ≥0∞) < minimalCTMCJumpTime (path false h) (0 + 1) :=
            ⟨by simp [minimalCTMCJumpTime], by simpa [path, minimalCTMCJumpTime, cast] using hh⟩
          have := Nat.find_min' he z; omega
        simp [path, states, nh]
    · simp only [false_iff]
      intro hh; apply he; exact ⟨0, by simp [minimalCTMCJumpTime],
        by simpa [path, minimalCTMCJumpTime, cast] using hh⟩
  rw [P, Measure.real, μ, emb.map_apply, event]
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
  have pre : ENNReal.ofReal ⁻¹' Ioi (ENNReal.ofReal t) = Ioi t := by
    ext x; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht
  simp only [q, minimalCTMCHoldingMeasure, OfNat.ofNat_ne_zero, ite_false, NNReal.coe_ofNat,
    Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi, pre]
  change (expMeasure 2).real (Ioi t) = _
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq (by norm_num), ite_eq_left ht]; ring

-- A finite explosion time must not be treated as just another visited original state.
example : let ω : (ℕ → ℕ) × (ℕ → ℝ≥0∞) := (id, fun k ↦ (1 / 2 : ℝ≥0∞) ^ (k + 1))
    minimalCTMCPath ω 1 = Sum.inr () := by
  intro ω
  have total : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) = 1 := by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]; norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have le (k : ℕ) : minimalCTMCJumpTime ω k ≤ (1 : ℝ≥0∞) := by
    rw [← total]; exact sum_le_tsum _
  unfold minimalCTMCPath; split_ifs with h
  · obtain ⟨k, _, hk⟩ := h; exact ((not_lt_of_ge (le (k + 1))) hk).elim
  · rfl

end MathlibExtTest.Probability.MinimalCTMCBackwardEquation
