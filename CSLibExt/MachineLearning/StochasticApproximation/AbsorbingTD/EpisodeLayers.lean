/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.Trajectory

/-!
# Squared episode-length bound by the survival sum

This module bounds the lintegral of the squared episode length under the
start-law episode measure by the weighted survival sum. The terminal-return
laws are genuine probability measures, and the model hypotheses are the
original nonnegative normalized combined-row, start-law, and return-law
assumptions.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*) [Fintype S] [Fintype T]

/-- Bound on the squared episode length by the weighted survival sum: the
lintegral of the squared real length under the true start-law episode law is
at most the sum over `k` of the real square `(k + 1)^2` times the genuine
survival mass `survivalProb`, cast to `ℝ≥0∞`. Each skeleton layer contributes
its weight times the square, and each row exits with total mass at most one. -/
theorem lintegral_sq_length_le_survival (C : ChainData S T)
    (h : IsAbsorbingModel S T C) :
    ∫⁻ ω, ‖((episodeLength S T ω.1 : ℝ)) ^ 2‖ₑ ∂episodeLaw S T C C.mu ≤
      ∑' k : ℕ, ENNReal.ofReal ((((k + 1 : ℕ) : ℝ)) ^ 2 *
        survivalProb S C.Q C.mu k) := by
  classical
  let W : ∀ k : ℕ, (Fin (k + 1) → S) → ℝ :=
    fun k s => C.mu (s 0) * ∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ)
  have hQnn : ∀ s s', 0 ≤ C.Q s s' := h.Q_nonneg
  have hUnn : ∀ s j, 0 ≤ C.U s j := h.U_nonneg
  have hmun : ∀ s, 0 ≤ C.mu s := h.mu_nonneg
  have hWnn : ∀ k (s : Fin (k + 1) → S), 0 ≤ W k s := by
    intro k s
    simp only [W]
    exact mul_nonneg (hmun _) (Finset.prod_nonneg fun ℓ _ => hQnn _ _)
  have hUle : ∀ s : S, ∑ j : T, C.U s j ≤ 1 := by
    intro s
    have hrow := h.row_sum s
    have hQsum : 0 ≤ ∑ s' : S, C.Q s s' :=
      Finset.sum_nonneg fun s' _ => hQnn s s'
    linarith
  have hSurv : ∀ k : ℕ, survivalProb S C.Q C.mu k = ∑ s : Fin (k + 1) → S, W k s := by
    intro k
    simp only [survivalProb, W]
  have hSkMeas : Measurable (fun sk : Skel S T => (episodeLength S T sk : ℝ)) :=
    measurable_from_top
  have hfMeas : Measurable (fun ω : Episode S T =>
      ‖((episodeLength S T ω.1 : ℝ)) ^ 2‖ₑ) :=
    Measurable.eNorm
      ((hSkMeas.comp (measurable_fst : Measurable (fun ω : Episode S T => ω.1))).pow_const 2)
  have hgMeas : ∀ sk : Skel S T, Measurable (fun y : ℝ => (sk, y)) :=
    fun sk => measurable_const.prodMk measurable_id
  have hprod : ∀ (k : ℕ) (s : Fin (k + 1) → S),
      (∏ ℓ : Fin k, ENNReal.ofReal (C.Q (s ℓ.castSucc) (s ℓ.succ))) =
        ENNReal.ofReal (∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ)) :=
    fun k s => (ENNReal.ofReal_prod_of_nonneg
      (fun ℓ _ => hQnn _ _)).symm
  have hskel : ∀ (k : ℕ) (s : Fin (k + 1) → S) (j : T),
      skelWeight S T C.Q C.U C.mu ⟨k, s, j⟩ =
        ENNReal.ofReal (W k s * C.U (s (Fin.last k)) j) := by
    intro k s j
    simp only [skelWeight, hprod, W]
    rw [ENNReal.ofReal_mul (mul_nonneg (hmun _)
      (Finset.prod_nonneg fun ℓ _ => hQnn _ _))]
    rw [ENNReal.ofReal_mul (hmun _)]
  have hone : ∀ sk : Skel S T,
      ∫⁻ _ω, ‖((episodeLength S T _ω.1 : ℝ)) ^ 2‖ₑ ∂
        (skelWeight S T C.Q C.U C.mu sk •
          Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2)) =
        skelWeight S T C.Q C.U C.mu sk *
          ENNReal.ofReal ((((sk.1 + 1 : ℕ) : ℝ)) ^ 2) := by
    intro sk
    rw [MeasureTheory.lintegral_smul_measure]
    have hbase := MeasureTheory.lintegral_map (μ := C.rho sk.2.2) hfMeas (hgMeas sk)
    have hconst : (fun y : ℝ => ‖((episodeLength S T (sk, y).1 : ℝ)) ^ 2‖ₑ) =
        fun _ => ENNReal.ofReal ((((sk.1 + 1 : ℕ) : ℝ)) ^ 2) := by
      funext y
      have hL : episodeLength S T sk = sk.1 + 1 := rfl
      change ‖((episodeLength S T sk : ℝ)) ^ 2‖ₑ = _
      rw [hL]
      exact Real.eNorm_of_nonneg (sq_nonneg _)
    rw [hbase, hconst, MeasureTheory.lintegral_const,
      (h.rho_prob sk.2.2).measure_univ, mul_one, smul_eq_mul]
  have hunfold : ∫⁻ ω, ‖((episodeLength S T ω.1 : ℝ)) ^ 2‖ₑ
      ∂episodeLaw S T C C.mu =
      ∑' sk : Skel S T, skelWeight S T C.Q C.U C.mu sk *
        ENNReal.ofReal ((((sk.1 + 1 : ℕ) : ℝ)) ^ 2) := by
    have heq : episodeLaw S T C C.mu = Measure.sum (fun sk : Skel S T =>
        skelWeight S T C.Q C.U C.mu sk •
          Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2)) := rfl
    rw [heq, MeasureTheory.lintegral_sum_measure]
    exact tsum_congr fun sk => hone sk
  rw [hunfold]
  let F : Skel S T → ℝ≥0∞ := fun sk =>
    skelWeight S T C.Q C.U C.mu sk *
      ENNReal.ofReal ((((sk.1 + 1 : ℕ) : ℝ)) ^ 2)
  have hsigma : (∑' sk : Skel S T, F sk) =
      ∑' k : ℕ, ∑' b : (Fin (k + 1) → S) × T, F ⟨k, b⟩ :=
    tsum_sigma (fun k b => F ⟨k, b⟩)
  rw [hsigma]
  apply tsum_le_tsum
  intro k
  have hfin : (∑' b : (Fin (k + 1) → S) × T, F ⟨k, b⟩) =
      ∑ b : (Fin (k + 1) → S) × T, F ⟨k, b⟩ := tsum_fintype _
  change (∑' b : (Fin (k + 1) → S) × T, F ⟨k, b⟩) ≤
      ENNReal.ofReal (((((k + 1 : ℕ) : ℝ)) ^ 2 * survivalProb S C.Q C.mu k))
  rw [hfin]
  have hfactor : (∑ b : (Fin (k + 1) → S) × T, F ⟨k, b⟩) =
      ENNReal.ofReal ((((k + 1 : ℕ) : ℝ)) ^ 2) *
        (∑ s : Fin (k + 1) → S, ∑ j : T,
          ENNReal.ofReal (W k s * C.U (s (Fin.last k)) j)) := by
    simp only [F, Fintype.sum_prod_type, hskel]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfactor]
  have hreal : (∑ s : Fin (k + 1) → S, ∑ j : T, W k s * C.U (s (Fin.last k)) j) ≤
      ∑ s : Fin (k + 1) → S, W k s := by
    apply Finset.sum_le_sum
    intro s _
    have hrow : (∑ j : T, W k s * C.U (s (Fin.last k)) j) ≤ W k s := by
      rw [← Finset.mul_sum]
      calc W k s * (∑ j : T, C.U (s (Fin.last k)) j)
          ≤ W k s * 1 :=
            mul_le_mul_of_nonneg_left (hUle _) (hWnn k s)
        _ = W k s := mul_one _
    exact hrow
  have hnn : ∀ (s : Fin (k + 1) → S) (j : T),
      0 ≤ W k s * C.U (s (Fin.last k)) j :=
    fun s j => mul_nonneg (hWnn k s) (hUnn _ _)
  have hlhs : (∑ s : Fin (k + 1) → S, ∑ j : T,
      ENNReal.ofReal (W k s * C.U (s (Fin.last k)) j)) =
      ENNReal.ofReal (∑ s : Fin (k + 1) → S, ∑ j : T,
        W k s * C.U (s (Fin.last k)) j) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun s _ =>
      Finset.sum_nonneg fun j _ => hnn s j)]
    apply Finset.sum_congr rfl
    intro s _
    exact (ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn s j)).symm
  have hEk : (∑ s : Fin (k + 1) → S, ∑ j : T,
      ENNReal.ofReal (W k s * C.U (s (Fin.last k)) j)) ≤
      ENNReal.ofReal (∑ s : Fin (k + 1) → S, W k s) := by
    rw [hlhs]
    exact ENNReal.ofReal_le_ofReal hreal
  have hb : (0 : ℝ) ≤ ((((k + 1 : ℕ) : ℝ)) ^ 2) := sq_nonneg _
  have hmul : ENNReal.ofReal ((((k + 1 : ℕ) : ℝ)) ^ 2 *
      survivalProb S C.Q C.mu k) =
      ENNReal.ofReal ((((k + 1 : ℕ) : ℝ)) ^ 2) *
        ENNReal.ofReal (∑ s : Fin (k + 1) → S, W k s) := by
    rw [hSurv k, ENNReal.ofReal_mul hb]
  rw [hmul]
  exact mul_le_mul_right hEk _

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
