/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RENETVARSelection
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Empirical slopes, undefined scores, tied candidate steps and first-increase stopping -/

open Domains.Biology.RecursiveElasticNetVAR MathlibExt.Probability.Statistics.ElasticNet
open MathlibExt.Probability.FiniteProbability Matrix Set

noncomputable section

private def series : Fin 4 → Fin 1 → ℝ := fun t _ => ![2, 3, 4, 3] t

private theorem series_admissible : AdmitsStandardization series := by
  refine ⟨by decide, fun k => ?_⟩
  norm_num [series, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_three]

private theorem design_eq : lagDesign series = (fun t _ => ![-1, 0, 1] t : Matrix (Fin 3) (Fin 1) ℝ)
    := by
  funext t k
  fin_cases t <;> norm_num [lagDesign, series, sampleZScore, sampleVarUnbiased_eq_sum_div,
    sampleMean_eq_sum_div, Fin.sum_univ_three]

private theorem response_eq (j : Fin 1) :
    centeredResponse series j = (![-1 / 3, 2 / 3, -1 / 3] : Fin 3 → ℝ) := by
  funext t
  fin_cases t <;> norm_num [centeredResponse, series, sampleMean_eq_sum_div, Fin.sum_univ_three]

-- With λ₁=0, λ₂=1 the uncentered normal equation gives 30/(29+1)=1. Centering the
-- lagged predictors and next-time responses gives zero covariance and fitted slope zero.
example (b : Fin 1 → ℝ) :
    (IsMinOn (weightedObjective (fun t k => series t.castSucc k : Matrix (Fin 3) (Fin 1) ℝ)
      (fun t => series t.succ 0) 0 1 1) univ b ↔ b 0 = 1) ∧
    (IsMinOn (weightedObjective (lagDesign series) (centeredResponse series 0) 0 1 1) univ b ↔
      b 0 = 0) := by
  rw [design_eq, response_eq]
  constructor
  · constructor
    · intro h
      have hl := isMinOn_univ_iff.mp h ![1]
      norm_num [series, weightedObjective, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one] at hl
      nlinarith [sq_nonneg (b 0 - 1)]
    · intro h; apply isMinOn_univ_iff.mpr; intro v
      norm_num [series, weightedObjective, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one, h]
      nlinarith [sq_nonneg (v 0 - 1)]
  · constructor
    · intro h
      have hl := isMinOn_univ_iff.mp h 0
      norm_num [weightedObjective, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one] at hl
      nlinarith [sq_nonneg (b 0)]
    · intro h; apply isMinOn_univ_iff.mpr; intro v
      norm_num [weightedObjective, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one, h]
      nlinarith [sq_nonneg (v 0)]

-- A constant lag column cannot have unit sample deviation; no empirical fit is admitted.
example (B : ℕ → Matrix (Fin 1) (Fin 1) ℝ) :
    ¬ IsEmpiricalVARFit (N := 3) (fun _ _ => 7) 0 1 ⟨1, by norm_num⟩ false B := by
  intro h
  have hv := h.1.2 0
  norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_three] at hv

-- Keep the tie at rounds 1 and 2, reject the increase at round 3, and do not look ahead to 0.
example : retainedRound (fun i => match i with | 0 => 5 | 1 | 2 => 3 | 3 => 4 | _ => 0) 4 = 2 := by
  have h₁ : (3 : WithTop ℝ) ≤ 5 := WithTop.coe_le_coe.mpr (by norm_num : (3 : ℝ) ≤ 5)
  have h₂ : ¬ (4 : WithTop ℝ) ≤ 3 := not_le.mpr
    (WithTop.coe_lt_coe.mpr (by norm_num : (3 : ℝ) < 4))
  simp [retainedRound, h₁, h₂]

-- An invalid initial model does not win by a fictitious later improvement.
example : retainedScore (fun i => if i = 0 then ⊤ else 0) 2 = ⊤ := by simp [retainedScore]

-- A zero residual variance is never assigned a finite logarithmic criterion.
example (r : NNReal) : modelCriterion false (0 : Matrix (Fin 3) (Fin 1) ℝ) 0 r 0 = ⊤ := by
  simp [modelCriterion, dotProduct]

private def emptyFit : CandidateRound (Fin 1) 1 where
  candidate := fun _ a => (if a = 0 then 0 else 2, 0)
  chosen := fun _ => 1

-- Run two ridge choices, two knots and two rounds on the four observations above. Every
-- candidate has the same zero optimum for the standardized, orthogonal response. Both
-- criterion and grid ties are accepted; the differing knots still have to be true minimizers.
example : IsRENETFit series ⟨1, by norm_num⟩ false false 1
    (fun i : Fin 2 => if i = 0 then 1 else 2) (fun _ _ => emptyFit) 1 0 := by
  have hmin (a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (w : Fin 1 → ℝ) (hw : 0 ≤ w 0)
      (j : Fin 1) : IsMinOn (weightedObjective (lagDesign series) (centeredResponse series j)
        a r w) univ 0 := by
    apply isMinOn_univ_iff.mpr
    intro v
    rw [design_eq, response_eq]
    norm_num [weightedObjective, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one]
    nlinarith [mul_nonneg ha (mul_nonneg hw (abs_nonneg (v 0))),
      mul_nonneg hr (sq_nonneg (v 0)), sq_nonneg (v 0)]
  have hval (r : NNReal) (j : Fin 1) :
      modelCriterion false (lagDesign series) (centeredResponse series j) r 0 =
        ((3 + 3 * Real.log (2 / 9) : ℝ) : WithTop ℝ) := by
    rw [design_eq, response_eq]; norm_num [modelCriterion, activeDegreesOfFreedom, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_one]
  have hm (r : NNReal) : emptyFit.matrix false r = 0 := by
    funext i j; simp [CandidateRound.matrix, reported, emptyFit]
  have hsum (r : NNReal) : summedCriterion emptyFit false false (lagDesign series)
      (centeredResponse series) r = ((3 + 3 * Real.log (2 / 9) : ℝ) : WithTop ℝ) := by
    simpa [summedCriterion, reported, emptyFit] using hval r 0
  refine ⟨series_admissible, ?_, ?_, ?_, ?_⟩
  · intro k n _ j a
    constructor
    · cases n with
      | zero => exact hmin _ _ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) _ zero_le_one j
      | succ n =>
        exact hmin _ _ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) _ (weight_pos _ _).le j
    · simp [emptyFit, reported]
  · simp only [retainedScore, hsum, WithTop.coe_ne_top, ite_false]
    exact WithTop.coe_ne_top
  · intro k; simp [hsum, retainedScore]
  · exact (hm _).symm

namespace StrictWinner

private def y : Fin 4 → Fin 1 → ℝ := fun t _ => ![0, 1, 2, 4] t
private def X : Matrix (Fin 3) (Fin 1) ℝ := fun t _ => ![-1, 0, 1] t
private def z : Fin 3 → ℝ := ![-4 / 3, -1 / 3, 5 / 3]
private def grid : Fin 2 → NNReal := ![1, 2]
private def knot : Fin 2 → NNReal := ![0, 3]
private def slope (k a : Fin 2) : ℝ := if a = 0 then ![1, 3 / 4] k else 0
private def round (pick : Fin 2 → Fin 2) (k : Fin 2) : CandidateRound (Fin 1) 1 where
  candidate := fun _ a => (knot a, fun _ => slope k a)
  chosen := fun _ => pick k

private theorem preprocess : AdmitsStandardization y ∧ lagDesign y = X ∧
    ∀ j, centeredResponse y j = z := by
  refine ⟨⟨by decide, fun _ => ?_⟩, ?_, ?_⟩
  · norm_num [y, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_three]
  · funext t j; fin_cases t <;> norm_num [lagDesign, X, y, sampleZScore,
      sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_three]
  · intro j; funext t; fin_cases t <;>
      norm_num [centeredResponse, y, z, sampleMean_eq_sum_div, Fin.sum_univ_three]

private theorem optimum (k a : Fin 2) : IsMinOn (weightedObjective X z (knot a) (grid k) 1)
    univ (fun _ => slope k a) := by
  apply isMinOn_univ_iff.mpr; intro b
  fin_cases k <;> fin_cases a <;>
    norm_num [weightedObjective, X, z, knot, grid, slope, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_one] <;>
    nlinarith [sq_nonneg (b 0 - 1), sq_nonneg (b 0 - 3 / 4), sq_nonneg (b 0), le_abs_self (b 0)]

-- One active column of squared length two: the ridge hat trace is 2/(2+r).
private theorem df_active (c : ℝ) (hc : c ≠ 0) (r : NNReal) (hr : r ≠ 0) :
    activeDegreesOfFreedom X (fun _ => c) r = 2 / (2 + r) := by
  classical
  let _ : DecidableEq (Fin 1) := fun a b => Classical.propDecidable (a = b)
  let _ : Unique {k : Fin 1 // (fun _ : Fin 1 => c) k ≠ 0} :=
    ⟨⟨⟨0, hc⟩⟩, fun _ => Subsingleton.elim _ _⟩
  have hb : (fun _ : Fin 1 => c) ≠ (0 : Fin 1 → ℝ) := fun h => hc (congrFun h 0)
  unfold activeDegreesOfFreedom
  rw [ite_eq_right hb, ite_eq_right hr, Matrix.trace_mul_cycle]
  simp [Matrix.inv_subsingleton, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.transpose_apply, X, Fin.sum_univ_three, Ring.inverse_eq_inv, div_eq_mul_inv]
  <;> ring

-- The two nonzero slopes have residual variances 2/9 and 31/72. The zero slope, obtained
-- at the other knot for either ridge, has residual variance 14/9 and no active columns.
private def bic (k a : Fin 2) : ℝ := if a = 0 then
  if k = 0 then 3 + 3 * Real.log (2 / 9) + 2 / 3 * Real.log 3
  else 3 + 3 * Real.log (31 / 72) + 1 / 2 * Real.log 3
  else 3 + 3 * Real.log (14 / 9)

private theorem candidate_bic (k a : Fin 2) :
    modelCriterion false X z (grid k) (fun _ => slope k a) = (bic k a : WithTop ℝ) := by
  have df : activeDegreesOfFreedom X (fun _ => slope k a) (grid k) =
      if a = 0 then 2 / (2 + (grid k : ℝ)) else 0 := by
    by_cases ha : a = 0
    · subst a; rw [ite_eq_left rfl]
      exact df_active _ (by fin_cases k <;> norm_num [slope]) _ (by fin_cases k <;> norm_num [grid])
    · rw [ite_eq_right ha]
      have hb : (fun _ : Fin 1 => slope k a) = 0 := by funext i; simp [slope, ha]
      simp only [hb, activeDegreesOfFreedom, ite_true]
  unfold modelCriterion
  dsimp only
  rw [df]
  fin_cases k <;> fin_cases a <;>
    norm_num [X, z, grid, slope, bic, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one]

private theorem bic_order : bic 0 0 < bic 1 0 ∧ ∀ k, bic k 0 < bic k 1 := by
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h₁ := Real.log_lt_log (by norm_num : 0 < 3 * (2 / 9 : ℝ) ^ 2)
    (by norm_num : 3 * (2 / 9 : ℝ) ^ 2 < (31 / 72 : ℝ) ^ 2)
  have h₂ := Real.log_lt_log (by norm_num : 0 < 3 * (31 / 72 : ℝ))
    (by norm_num : 3 * (31 / 72 : ℝ) < 14 / 9)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h₁
  rw [Real.log_mul (by norm_num) (by norm_num)] at h₂
  constructor
  · norm_num [bic]; linarith
  · intro k; fin_cases k <;> norm_num [bic] <;> linarith

private theorem gene_score (pick : Fin 2 → Fin 2) (k a : Fin 2) (j : Fin 1) :
    modelCriterion false (lagDesign y) (centeredResponse y j) (grid k)
      (reported (round pick k) false (grid k) j a) = (bic k a : WithTop ℝ) := by
  simpa only [preprocess.2.1, preprocess.2.2, round, reported, Bool.false_eq_true, ite_false,
    one_smul] using candidate_bic k a

private theorem grid_score (pick : Fin 2 → Fin 2) (k : Fin 2) :
    retainedScore (fun _ => summedCriterion (round pick k) false false (lagDesign y)
      (centeredResponse y) (grid k)) 0 = (bic k (pick k) : WithTop ℝ) := by
  have h : summedCriterion (round pick k) false false (lagDesign y) (centeredResponse y) (grid k) =
      (bic k (pick k) : WithTop ℝ) := by
    simpa only [summedCriterion, Fin.sum_univ_one, round] using gene_score pick k (pick k) 0
  simp only [retainedScore, h, WithTop.coe_ne_top, ite_false]

-- A full one-round selection, not just an ordering of hand-supplied scores. Both losing
-- candidates and the losing ridge are rejected even if their reported output is supplied.
example (pick : Fin 2 → Fin 2) (choice : Fin 2) (B : Matrix (Fin 1) (Fin 1) ℝ) :
    IsRENETFit y ⟨1, by norm_num⟩ false false 0 grid (fun k _ => round pick k) choice B ↔
      (∀ k, pick k = 0) ∧ choice = 0 ∧ B = fun _ _ => 1 := by
  have output (k : Fin 2) : (round pick k).matrix false (grid k) = fun _ _ => slope k (pick k) := by
    funext i j; simp [CandidateRound.matrix, reported, round]
  constructor
  · rintro ⟨_, hfit, _, hgrid, hout⟩
    have hp (k : Fin 2) : pick k = 0 := by
      have hs := (hfit k 0 (Nat.zero_le _) 0 0).2
      change modelCriterion _ _ _ _ (reported (round pick k) false (grid k) 0 (pick k)) ≤ _ at hs
      rw [gene_score, gene_score] at hs
      have hle := WithTop.coe_le_coe.mp hs
      by_contra hn
      have he : pick k = 1 := by omega
      rw [he] at hle
      exact (bic_order.2 k).not_ge hle
    have hg := hgrid 0
    rw [grid_score, grid_score, hp, hp] at hg
    have hle := WithTop.coe_le_coe.mp hg
    have hc : choice = 0 := by
      by_contra hn
      have he : choice = 1 := by omega
      rw [he] at hle
      exact bic_order.1.not_ge hle
    exact ⟨hp, hc, hout.trans <| by rw [output, hp, hc]; rfl⟩
  · rintro ⟨hp, rfl, rfl⟩
    refine ⟨preprocess.1, ?_, ?_, ?_, ?_⟩
    · intro k n hn j a
      have hn' : n = 0 := by split at hn <;> omega
      subst n
      constructor
      · simpa only [preprocess.2.1, preprocess.2.2, round] using optimum k a
      · change modelCriterion _ _ _ _ (reported (round pick k) false (grid k) j (pick k)) ≤ _
        rw [gene_score, gene_score, hp]
        apply WithTop.coe_le_coe.mpr
        fin_cases a
        · exact le_rfl
        · exact (bic_order.2 k).le
    · rw [grid_score]; exact WithTop.coe_ne_top
    · intro k; rw [grid_score, grid_score, hp, hp]
      apply WithTop.coe_le_coe.mpr
      fin_cases k
      · exact le_rfl
      · exact bic_order.1.le
    · rw [output, hp]; rfl

end StrictWinner
