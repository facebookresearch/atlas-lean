/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.PrettyGoodMeasurement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped InnerProductSpace Matrix
open HermitianMat PEnsemble

namespace PrettyGoodMeasurementExamples

private noncomputable def prior : ProbDistribution Bool :=
  ProbDistribution.mk' (fun i ↦ if i then 3/4 else 1/4)
    (by intro i; cases i <;> norm_num) (by norm_num [Fintype.sum_bool])

-- Both labels prepare the first basis state in two dimensions: the average has rank one.
private noncomputable def e : PEnsemble (Fin 2) Bool :=
  ⟨fun _ ↦ _root_.Ket.basis 0, prior⟩

private noncomputable abbrev σ := MState.pure (_root_.Ket.basis (0 : Fin 2))

private lemma effects (i : Bool) :
    (prettyGoodMeasurement e).mats i = (prior i : ℝ) • 1 := by
  let R := (Ensemble.mix (Ensemble.toMEnsemble e)).M
  let D := (R ^ (-1/2 : ℝ)).mat
  let F := σ.M.conj D + R.kerProj
  have hf (j : Bool) : (prettyGoodMeasurement e).mats j = (prior j : ℝ) • F := by
    change ((prior j : ℝ) • σ.M).conj D + _ = _
    rw [show F = σ.M.conj D + R.kerProj from rfl, smul_add]
    congr 1
    apply Subtype.ext
    change D * ((prior j : ℝ) • σ.M.mat) * Dᴴ = (prior j : ℝ) • (D * σ.M.mat * Dᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hn := (prettyGoodMeasurement e).normalized
  simp only [hf, ← Finset.sum_smul, prior.normalized, one_smul] at hn
  rw [hf, hn]

private noncomputable def guessTrue : POVM Bool (Fin 2) where
  mats i := if i then 1 else 0
  nonneg i := by cases i <;> simp
  normalized := by simp

-- The pretty-good measurement guesses according to the priors and succeeds with 5/8.
-- Guessing the more likely label every time attains the optimum 3/4, whose square is 9/16.
example : discriminationSuccess e (prettyGoodMeasurement e) = 5/8 ∧
    discriminationSuccess e guessTrue = 3/4 ∧
    IsGreatest (Set.range (discriminationSuccess e)) (3/4) ∧
    9/16 ≤ discriminationSuccess e (prettyGoodMeasurement e) := by
  have val (M : POVM Bool (Fin 2)) : discriminationSuccess e M =
      (3/4) * ⟪M.mats true, σ.M⟫_ℝ + (1/4) * ⟪M.mats false, σ.M⟫_ℝ := by
    rw [discriminationSuccess, Fintype.sum_bool]; rfl
  have hpgm : discriminationSuccess e (prettyGoodMeasurement e) = 5/8 := by
    rw [val, effects, effects]
    simp only [HermitianMat.inner_smul_left, one_inner, σ.tr]
    change 3/4 * ((3/4) * 1) + 1/4 * ((1/4) * 1) = (5/8 : ℝ)
    norm_num
  have hg : discriminationSuccess e guessTrue = 3/4 := by
    rw [val]; change _ * ⟪(1 : HermitianMat (Fin 2) ℂ), σ.M⟫_ℝ + _ * ⟪0, σ.M⟫_ℝ = _
    simp only [one_inner, σ.tr, HermitianMat.inner_zero_left, mul_one, mul_zero, add_zero]
  have hm : IsGreatest (Set.range (discriminationSuccess e)) (3/4) := by
    refine ⟨⟨guessTrue, hg⟩, ?_⟩
    rintro s ⟨M, rfl⟩
    have hn : ⟪M.mats true, σ.M⟫_ℝ + ⟪M.mats false, σ.M⟫_ℝ = 1 := by
      rw [← HermitianMat.inner_add_left, ← Fintype.sum_bool, M.normalized, one_inner, σ.tr]
    rw [val]; linarith [inner_ge_zero (M.nonneg false) σ.nonneg]
  obtain ⟨M, hmax, hbound⟩ := barnum_knill e
  rw [hmax.unique hm] at hbound
  exact ⟨hpgm, hg, hm, by norm_num at hbound ⊢; exact hbound⟩

end PrettyGoodMeasurementExamples
