/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RecordAges
import MathlibExt.Analysis.SpecialFunctions.DickmanDeBruijnExistsUnique
import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # A censored final age, order-sensitive probabilities, and the half-horizon tail -/

noncomputable section
open ProbabilityTheory MeasureTheory Filter Topology Finset
namespace MathlibExtTest.Probability.RecordAges

-- Each strict record contributes exactly one entry, regardless of ties or censoring.
private lemma length_eq_record_count {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (upperRecordAges X n ω).length = {i : Fin n | ω ∈ upperRecord X i.val}.ncard := by
  classical
  have hcount : {i : Fin n | ω ∈ upperRecord X i.val}.ncard =
      ∑ i : Fin n, (upperRecord X i.val).indicator (1 : Ω → ℕ) ω := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter]
    simp [Set.indicator_apply]
  rw [hcount, Fin.sum_univ_eq_sum_range (fun k ↦ (upperRecord X k).indicator (1 : Ω → ℕ) ω)]
  clear hcount
  induction n with
  | zero => simp [upperRecordAges]
  | succ n ih =>
    rw [sum_range_succ, upperRecordAges]
    by_cases h : ω ∈ upperRecord X n <;> simp [h, ih, Set.indicator_apply]

-- A tie with the first observation is not a new record. The final record is still running.
example : upperRecordAges (fun k (_ : Unit) ↦ if k < 2 then (4 : ℝ) else 5) 3 () = [1, 2] := by
  norm_num [upperRecordAges, upperRecord]
  intro j hj; interval_cases j <;> norm_num

private abbrev γ := gaussianReal 0 1
private abbrev P := Measure.infinitePi (fun _ : ℕ ↦ γ)
private abbrev X (k : ℕ) (ω : ℕ → ℝ) := ω k
private lemma law (i : ℕ) : MeasurePreserving (X i) P γ := measurePreserving_eval_infinitePi _ _
private lemma ind : iIndepFun X P :=
  iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
private lemma cdf_cont : Continuous (cdf γ) := continuous_cdf_gaussianReal 0 one_ne_zero

-- Reversing the same three durations changes the probability by a factor of five.
example : P.real {ω | upperRecordAges X 6 ω = [3, 2, 1]} = 1 / 18 ∧
    P.real {ω | upperRecordAges X 6 ω = [1, 2, 3]} = 1 / 90 := by
  constructor
  · have h := upperRecordAges_joint law ind cdf_cont [3, 2, 1] (by decide)
    simp [Fin.prod_univ_succ, List.drop] at h; norm_num at h; exact h
  · have h := upperRecordAges_joint law ind cdf_cont [1, 2, 3] (by decide)
    simp [Fin.prod_univ_succ, List.drop] at h; norm_num at h; exact h

-- Deletion at horizon zero: the list is the single age $a+1$ with probability $1/(a+1)$.
example (a : ℕ) : P.real {ω | upperRecordAges X (a + 1) ω = [a + 1]} = 1 / (a + 1) := by
  have h := upperRecordAges_delete_latest law ind cdf_cont 0 a (· = [])
  have e₁ : {ω | ∃ l, upperRecordAges X (0 + a + 1) ω = (a + 1) :: l ∧ l = []} =
      {ω | upperRecordAges X (a + 1) ω = [a + 1]} := by ext; simp
  have e₂ : {ω | upperRecordAges X 0 ω = []} = Set.univ := by ext; simp [upperRecordAges]
  rw [e₁, e₂, probReal_univ] at h; rw [h]; push_cast; ring

-- Finite cutoff: with three observations no age exceeds two with probability 2/3.
example : P.real {ω | ∀ a ∈ upperRecordAges X 3 ω, a ≤ 2} = 2 / 3 := by
  let S := {ω | ∃ l, upperRecordAges X (0 + 2 + 1) ω = (2 + 1) :: l ∧ True}
  have hS : S = (upperRecord X 1)ᶜ ∩ (upperRecord X 2)ᶜ := by
    ext ω
    have h0 : ω ∈ upperRecord X 0 := by simp [upperRecord]
    by_cases h1 : ω ∈ upperRecord X 1 <;> by_cases h2 : ω ∈ upperRecord X 2 <;>
      simp [S, upperRecordAges, h0, h1, h2]
  have he : {ω | ∀ a ∈ upperRecordAges X 3 ω, a ≤ 2} = Sᶜ := by
    ext ω
    have h0 : ω ∈ upperRecord X 0 := by simp [upperRecord]
    by_cases h1 : ω ∈ upperRecord X 1 <;> by_cases h2 : ω ∈ upperRecord X 2 <;>
      simp [S, upperRecordAges, h0, h1, h2]
  have hm (k : ℕ) : MeasurableSet (upperRecord X k) :=
    measurableSet_upperRecord (fun i ↦ (law i).measurable) k
  have hp : P.real S = 1 / 3 := by
    have h := upperRecordAges_delete_latest law ind cdf_cont 0 2 (fun _ ↦ True)
    simp only [Set.ofPred_true, probReal_univ] at h
    rw [h]; norm_num
  rw [he, measureReal_compl (by rw [hS]; exact (hm 1).compl.inter (hm 2).compl), probReal_univ,
    hp]
  norm_num

private lemma at_two {ρ : ℝ → ℝ} (h : Real.IsDickmanDeBruijn ρ) : ρ 2 = 1 - Real.log 2 := by
  let f (x : ℝ) := ρ x + Real.log x
  have hder (x) (hx : x ∈ Set.Ioo (1 : ℝ) 2) : HasDerivAt f 0 x := by
    have hd := h.delay_eq hx.1
    rw [h.eq_one_of_nonneg_of_le_one (by linarith [hx.1]) (by linarith [hx.2])] at hd
    have h₀ : 0 < x := by linarith [hx.1]
    convert (h.differentiableAt_of_one_lt hx.1).hasDerivAt.add (Real.hasDerivAt_log h₀.ne') using 1
    field_simp; linarith
  have hc₁ : ContinuousOn ρ (Set.Icc (1 : ℝ) 2) :=
    h.continuousOn_Ici.mono fun _ hx ↦ zero_le_one.trans hx.1
  have hc₂ : ContinuousOn Real.log (Set.Icc (1 : ℝ) 2) :=
    Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (zero_lt_one.trans_le hx.1)
  have hc : ContinuousOn f (Set.Icc 1 2) := hc₁.add hc₂
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope f (by norm_num : (1 : ℝ) < 2) hc
    (fun x hx ↦ (hder x hx).differentiableAt.differentiableWithinAt)
  rw [(hder x hx).deriv] at he; dsimp only [f] at he
  rw [h.eq_one_of_nonneg_of_le_one zero_le_one le_rfl, Real.log_one] at he
  norm_num at he; linarith

-- With limiting probability 1 − log 2 no age exceeds half the horizon (ties included).
example : Tendsto (fun n : ℕ ↦ P.real {ω | ∀ a ∈ upperRecordAges X n ω, 2 * a ≤ n})
    atTop (𝓝 (1 - Real.log 2)) := by
  obtain ⟨ρ, hρ, _⟩ := Real.existsUnique_isDickmanDeBruijn
  have H := upperRecordAges_longest_limit law ind cdf_cont hρ (by norm_num : 0 < (1 / 2 : ℝ))
  norm_num [at_two hρ] at H
  apply H.congr; intro n; congr 1; ext ω
  simp only [Set.mem_ofPred_eq]; apply forall_congr'; intro a; apply forall_congr'; intro _
  have he : (2 : ℝ) * a ≤ n ↔ 2 * a ≤ n := by exact_mod_cast Iff.rfl
  rw [← he]; constructor <;> intro hh <;> linarith

end MathlibExtTest.Probability.RecordAges
