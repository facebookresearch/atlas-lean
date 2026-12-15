/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.HiddenMarkovMLEConsistency
import CSLibExt.MachineLearning.Sequence.HiddenMarkovLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases

/-!
# A two-parameter Bernoulli example of hidden Markov MLE consistency

The singleton hidden state emits a biased binary observation. The two parameters exchange the
biases. The true law is constructed as an independent product; the estimator picks the higher
of the two finite-sample likelihoods, including a specified tie rule.
-/

namespace DomainsTest.Biology.ComputationalBiology.HiddenMarkovMLEConsistency

open WantedExt.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyWanted
open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.MachineLearning.Sequence.HiddenMarkovLaw (extend pathProb_congr)
open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped ENNReal

private abbrev Param := EuclideanSpace ℝ (Fin 1)
private def alt : Param := WithLp.toLp 2 (fun _ => 1)
private noncomputable def b (θ : Param) (y : Fin 2) : ℝ :=
  if y = 0 then (1 + θ 0) / 3 else (2 - θ 0) / 3

private noncomputable def B : HMMFamily 1 1 2 :=
  ⟨{0, alt}, fun _ _ _ => 1, fun θ _ y => b θ y, fun _ _ => 1⟩

private theorem B_regular : B.Regular := by
  refine ⟨⟨0, by simp [B]⟩, ((Set.finite_singleton alt).insert 0).isCompact,
    fun _ _ => continuousOn_const, ?_, fun _ => continuousOn_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i y
    change ContinuousOn (fun θ : Param => b θ y) B.Θ
    have hc : Continuous (fun θ : Param => θ 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
    by_cases h : y = 0
    · simp only [b, ite_eq_left h]
      exact ((continuous_const.add hc).div_const 3).continuousOn
    · simp only [b, ite_eq_right h]
      exact ((continuous_const.sub hc).div_const 3).continuousOn
  · intro θ hθ i j
    norm_num [B]
  · intro θ hθ i y
    have hθ' : θ = 0 ∨ θ = alt := by simpa [B] using hθ
    rcases hθ' with rfl | rfl <;> fin_cases y <;> norm_num [B, b, alt]
  · intro θ hθ i
    simp [B]
  · intro θ hθ i
    change (∑ y : Fin 2, b θ y) = 1
    rw [Fin.sum_univ_two, b, b, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring
  · intro θ hθ i
    norm_num [B]
  · intro θ hθ
    simp [B]
  · intro θ hθ i
    simp [B]

private theorem likelihood_binary (θ : Param) (x : ℕ → Fin 2) (n : ℕ) :
    likelihood (B.toHMM θ) x n = ∏ i ∈ Finset.range (n + 1), b θ (x i) := by
  simp only [likelihood_eq_sum_forward, Fin.sum_univ_one]
  induction n with
  | zero => simp [forward, HMMFamily.toHMM, B]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    simp only [forward, Fin.sum_univ_one, HMMFamily.toHMM, B, mul_one] at ih ⊢
    rw [ih]

private theorem b_zero_nonneg (y : Fin 2) : 0 ≤ b 0 y :=
  (B_regular.e_pos 0 (by simp [B]) 0 y).le

private noncomputable def bit : PMF (Fin 2) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (b 0 y)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (b_zero_nonneg 0) (b_zero_nonneg 1)]
    norm_num [b])

private noncomputable def Q : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ => bit.toMeasure)

private theorem Q_obs : B.IsObsLaw 0 Q := by
  intro n x
  have he : {ω : ℕ → Fin 2 | ∀ i : Fin (n + 1), ω i = x i} =
      (Finset.range (n + 1) : Set ℕ).pi (fun i => {x i}) := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_singleton_iff]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩
  have hb (j : Fin 2) : (bit.toMeasure {j}).toReal = b 0 j := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
    simp only [bit, PMF.ofFintype_apply, ENNReal.toReal_ofReal (b_zero_nonneg j)]
  rw [he, measureReal_def, Q, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod, likelihood_binary]
  exact Finset.prod_congr rfl fun i _ => hb (x i)

private theorem prefix_logLik (θ : Param) (x y : ℕ → Fin 2) (n : ℕ)
    (h : ∀ i ≤ n, x i = y i) : B.logLik θ n x = B.logLik θ n y := by
  simp_rw [HMMFamily.logLik, likelihood,
    pathProb_congr (Fin 1) (Fin 2) (B.toHMM θ) x y n h]

private noncomputable def fit (n : ℕ) (x : ℕ → Fin 2) : Param :=
  if B.logLik alt n x ≤ B.logLik 0 n x then 0 else alt

private theorem fit_spec : B.IsMLE fit := by
  intro n
  have hfit (x y : ℕ → Fin 2) (h : ∀ i ≤ n, x i = y i) : fit n x = fit n y := by
    simp only [fit, prefix_logLik _ x y n h]
  refine ⟨hfit, ?_, ?_⟩
  · have hm : Measurable (fun x : ℕ → Fin 2 => fun i : Fin (n + 1) => x i) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
    have he : fit n = (fun v : Fin (n + 1) → Fin 2 => fit n (extend n v)) ∘
        (fun x : ℕ → Fin 2 => fun i : Fin (n + 1) => x i) := by
      funext x
      apply hfit
      intro i hi
      change x i = extend n (fun j => x j) i
      simp [Cslib.MachineLearning.Sequence.HiddenMarkovLaw.extend, hi]
    rw [he]
    exact (measurable_of_countable _).comp hm
  · intro x
    by_cases h : B.logLik alt n x ≤ B.logLik 0 n x
    · rw [fit, ite_eq_left h]
      refine ⟨by simp [B], fun θ hθ => ?_⟩
      have hθ' : θ = 0 ∨ θ = alt := by simpa [B] using hθ
      rcases hθ' with rfl | rfl
      · exact le_rfl
      · exact h
    · rw [fit, ite_eq_right h]
      refine ⟨by simp [B], fun θ hθ => ?_⟩
      have hθ' : θ = 0 ∨ θ = alt := by simpa [B] using hθ
      rcases hθ' with rfl | rfl
      · exact (lt_of_not_ge h).le
      · exact le_rfl

example : ∀ᵐ x ∂Q, Tendsto (fun n => fit n x) atTop (𝓝 0) := by
  have : IsProbabilityMeasure Q := by unfold Q; infer_instance
  apply tendsto_mle_of_identifiable B B_regular 0 (by simp [B]) _ Q Q_obs fit fit_spec
  intro θ hθ he
  have hθ' : θ = 0 ∨ θ = alt := by simpa [B] using hθ
  rcases hθ' with rfl | rfl
  · rfl
  · have hn := he 0 (fun _ => (0 : Fin 2))
    rw [likelihood_binary, likelihood_binary] at hn
    norm_num [b, alt] at hn

end DomainsTest.Biology.ComputationalBiology.HiddenMarkovMLEConsistency
