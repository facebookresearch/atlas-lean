/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.GraphSISExtinctionTimeComplete

open MeasureTheory ProbabilityTheory Finset
open WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted
open scoped NNReal ENNReal

namespace DomainsTest.Biology.Epidemiology.GraphSISExtinctionTimeComplete

-- Helper: `sisRateMatrix G β 1` is a rate matrix whenever `0 ≤ β`.
private lemma isRateMatrix_sis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {β : ℝ} (hβ : 0 ≤ β) :
    IsRateMatrix (sisRateMatrix G β 1) := by
  classical
  refine ⟨fun S T hST => ?_, fun S => ?_⟩
  · simp only [sisRateMatrix, hST.symm, ↓reduceIte, jumpRate]
    refine Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
    · split_ifs <;> norm_num
    · split_ifs
      · positivity
      · exact le_rfl
  · simp only [sisRateMatrix]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S)]
    simp only [↓reduceIte]
    have her : ∑ x ∈ univ.erase S, (if x = S then -∑ U ∈ univ.erase S, jumpRate G β 1 S U
        else jumpRate G β 1 S x) = ∑ x ∈ univ.erase S, jumpRate G β 1 S x :=
      Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
    rw [her, neg_add_cancel]

-- Helper: on the 1-vertex graph `⊥ : SimpleGraph Unit`, the adjacency matrix is `0`,
-- so `adjSpectralRadius (⊥ : SimpleGraph Unit) = 0`.
open Classical in
private lemma adjSpectralRadius_unit :
    adjSpectralRadius (⊥ : SimpleGraph Unit) = 0 := by
  unfold adjSpectralRadius
  have hzero : (@SimpleGraph.adjMatrix ℝ Unit ⊥
      (fun _ _ => Classical.propDecidable _) _ _).map (algebraMap ℝ ℂ) = 0 := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  rw [hzero]
  have hrad : spectralRadius ℂ (0 : Matrix Unit Unit ℂ) = 0 := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun z hz => ?_) zero_le
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      sub_zero] at hz
    simp [Matrix.algebraMap_eq_diagonal] at hz
    simp [hz]
  simp [hrad]

-- Positive test for `prob_ne_empty_le` on the 1-vertex graph (`X₀ = univ`, `t = 1`, `β = 1/2`):
-- nonzero survival probability bound `Real.exp (-1)`.
example :
    (ctmcInputMeasure
      (isRateMatrix_sis (⊥ : SimpleGraph Unit) (by norm_num : (0 : ℝ) ≤ 1 / 2))).real
        {ω | ctmcPath (sisRateMatrix (⊥ : SimpleGraph Unit) (1 / 2) 1) univ ω 1 ≠ ∅} ≤
      Real.exp (-1) := by
  have hconn : (⊥ : SimpleGraph Unit).Connected :=
    ⟨fun u v => by cases u; cases v; exact ⟨SimpleGraph.Walk.nil⟩⟩
  have h := prob_ne_empty_le (⊥ : SimpleGraph Unit) hconn (1 / 2) (by norm_num)
    (by rw [adjSpectralRadius_unit]; norm_num)
    (isRateMatrix_sis (⊥ : SimpleGraph Unit) (by norm_num)) univ 1
  simpa [adjSpectralRadius_unit] using h

-- Positive test for `lintegral_extinctionTime_le` on the 1-vertex graph (`X₀ = univ`, `β = 1/2`):
-- nonzero expected extinction time bound `1`.
example :
    ∫⁻ ω, ctmcHittingTime (sisRateMatrix (⊥ : SimpleGraph Unit) (1 / 2) 1) univ {∅} ω
        ∂(ctmcInputMeasure (isRateMatrix_sis (⊥ : SimpleGraph Unit)
          (by norm_num : (0 : ℝ) ≤ 1 / 2))) ≤ 1 := by
  have hconn : (⊥ : SimpleGraph Unit).Connected :=
    ⟨fun u v => by cases u; cases v; exact ⟨SimpleGraph.Walk.nil⟩⟩
  have h := lintegral_extinctionTime_le (⊥ : SimpleGraph Unit) hconn (1 / 2) (by norm_num)
    (by rw [adjSpectralRadius_unit]; norm_num)
    (isRateMatrix_sis (⊥ : SimpleGraph Unit) (by norm_num)) univ
  simpa [adjSpectralRadius_unit] using h

-- Negative boundary test: when `β * adjSpectralRadius G < 1` fails (`G = ⊤ : SimpleGraph (Fin 2)`
-- has `adjSpectralRadius = 1`, `β = 2`, while `G.Connected`, `0 < β`, `IsRateMatrix` all hold),
-- the stated upper bound in `lintegral_extinctionTime_le` becomes `0` and fails for `X₀ = univ`.
open Classical in
example :
    let G : SimpleGraph (Fin 2) := ⊤
    let hQ := isRateMatrix_sis G (by norm_num : (0 : ℝ) ≤ 2)
    G.Connected ∧ (0 : ℝ) < 2 ∧ ¬ ((2 : ℝ) * adjSpectralRadius G < 1) ∧
      ¬ (∫⁻ ω, ctmcHittingTime (sisRateMatrix G 2 1) univ {∅} ω ∂(ctmcInputMeasure hQ) ≤
        ENNReal.ofReal
          ((Real.log (Fintype.card (Fin 2)) + 1) / (1 - 2 * adjSpectralRadius G))) := by
  intro G hQ
  have hconn : G.Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons (by simp [G, h]) SimpleGraph.Walk.nil⟩
  have hρ1 : 1 ≤ adjSpectralRadius G := by
    unfold adjSpectralRadius
    set M : Matrix (Fin 2) (Fin 2) ℂ :=
      (@SimpleGraph.adjMatrix ℝ (Fin 2) G
        (fun _ _ => Classical.propDecidable _) _ _).map (algebraMap ℝ ℂ)
    have hM : M = !![0, 1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, G, SimpleGraph.adjMatrix_apply]
    have hmem : (1 : ℂ) ∈ spectrum ℂ M := by
      rw [hM, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        Matrix.det_fin_two]
      simp [Matrix.algebraMap_eq_diagonal]
    have hspec_fin : spectralRadius ℂ M ≠ ⊤ := by
      have hspec : ∀ z : ℂ, z ∈ spectrum ℂ M → z = 1 ∨ z = -1 := by
        intro z hz
        rw [hM, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
          Matrix.det_fin_two] at hz
        simp [Matrix.algebraMap_eq_diagonal] at hz
        have : (z - 1) * (z + 1) = 0 := by linear_combination hz
        rcases mul_eq_zero.mp this with h1 | h2
        · left; linear_combination h1
        · right; linear_combination h2
      have hle1 : spectralRadius ℂ M ≤ 1 := by
        rw [spectralRadius_eq_of_unital]
        refine iSup₂_le fun z hz => ?_
        rcases hspec z hz with rfl | rfl <;> simp
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    have h1 : (1 : ℝ≥0∞) ≤ spectralRadius ℂ M := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup_of_le (1 : ℂ) (le_iSup_of_le hmem (by simp))
    simpa [M] using ENNReal.toReal_mono hspec_fin h1
  refine ⟨hconn, by norm_num, by linarith, ?_⟩
  have hrhs : ENNReal.ofReal
      ((Real.log (Fintype.card (Fin 2)) + 1) / (1 - 2 * adjSpectralRadius G)) = 0 := by
    apply ENNReal.ofReal_eq_zero.mpr
    have hnum : 0 ≤ Real.log (Fintype.card (Fin 2)) + 1 := by
      have h1 : (1 : ℝ) ≤ (Fintype.card (Fin 2) : ℝ) := by norm_num
      linarith [Real.log_nonneg h1]
    exact div_nonpos_of_nonneg_of_nonpos hnum (by linarith)
  rw [hrhs, nonpos_iff_eq_zero]
  intro hzero
  have hmem : (univ : Finset (Fin 2)) ∉ ({∅} : Set (Finset (Fin 2))) := by
    simp [Finset.univ_eq_empty_iff]
  have hdiag : sisRateMatrix G 2 1 univ univ = -2 := by
    simp only [sisRateMatrix, ↓reduceIte, jumpRate, G]
    rw [Finset.sum_eq_add ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))]
    · have hc0 : (univ.filter fun x : Fin 2 => ({0} : Finset (Fin 2)) = univ.erase x).card = 1 :=
        by decide
      have hc1 : (univ.filter fun x : Fin 2 => ({1} : Finset (Fin 2)) = univ.erase x).card = 1 :=
        by decide
      simp [hc0, hc1]
      norm_num
    · decide
    · intro x hx ⟨h0, h1⟩
      have : x = ∅ := by revert x hx h0 h1; decide
      subst this; simp; decide
    · simp
    · simp
  have hlt := hQ.lintegral_ctmcHittingTime (A := {∅}) hmem (by rw [hdiag]; norm_num)
  rw [hzero, hdiag] at hlt
  have hle : ENNReal.ofReal (1 / -(-2 : ℝ)) ≤ 0 := by
    rw [hlt]; exact le_self_add
  norm_num at hle

end DomainsTest.Biology.Epidemiology.GraphSISExtinctionTimeComplete
