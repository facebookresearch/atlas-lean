/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ExtremePOVM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # The real trine on a complex qubit

The three directions are 120 degrees apart. Each effect is one sixth of the outer
product of a length-two vector with itself, hence two thirds of a projection.
-/

namespace TrineTest

open Matrix
open scoped ComplexOrder
noncomputable section

/-- Three equally spaced vectors of length two in the real plane inside `ℂ²`. -/
private def v : Fin 3 → Fin 2 → ℂ :=
  ![![2, 0], ![-1, (Real.sqrt 3 : ℝ)], ![-1, -(Real.sqrt 3 : ℝ)]]

/-- The trine effects, in outer-product form to witness positivity and rank. -/
private def effect (x : Fin 3) : HermitianMat (Fin 2) ℂ :=
  ⟨(1 / 6 : ℝ) • vecMulVec (v x) (star (v x)),
    ((posSemidef_vecMulVec_self_star (v x)).smul (show 0 ≤ (1 / 6 : ℝ) by norm_num)).1⟩

/-- Explicit matrices in the computational basis. -/
private lemma effect_mat (x : Fin 3) : (effect x).mat =
    ![!![2/3, 0; 0, 0], !![1/6, -(Real.sqrt 3 : ℂ)/6; -(Real.sqrt 3 : ℂ)/6, 1/2],
      !![1/6, (Real.sqrt 3 : ℂ)/6; (Real.sqrt 3 : ℂ)/6, 1/2]] x := by
  have hs : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Matrix.ext
  intro i j
  change ((1 / 6 : ℝ) • (v x i * star (v x j))) = _
  fin_cases x <;> fin_cases i <;> fin_cases j <;>
    norm_num [v, Complex.real_smul, hs, Matrix.of_apply] <;> ring

/-- The three positive effects sum to the identity, not merely to a scalar. -/
private def trine : POVM (Fin 3) (Fin 2) where
  mats := effect
  nonneg x := HermitianMat.zero_le_iff.mpr <|
    (posSemidef_vecMulVec_self_star (v x)).smul (show 0 ≤ (1 / 6 : ℝ) by norm_num)
  normalized := by
    apply HermitianMat.ext
    simp only [Fin.sum_univ_three, HermitianMat.mat_add, HermitianMat.mat_one, effect_mat]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply] <;> ring

private lemma rank_one (x : Fin 3) : (trine.mats x).mat.rank = 1 := by
  have hu : (effect x).mat.rank ≤ 1 := by
    change ((1 / 6 : ℝ) • vecMulVec (v x) (star (v x))).rank ≤ 1
    rw [← smul_vecMulVec]
    exact rank_vecMulVec_le _ _
  have hn : (effect x).mat.rank ≠ 0 := by
    intro h
    have h00 := congrFun₂ (zero_rank_eq_zero h) 0 0
    rw [effect_mat] at h00
    fin_cases x <;> norm_num [Matrix.of_apply] at h00
  change (effect x).mat.rank = 1
  omega

private lemma independent : LinearIndependent ℝ trine.mats := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have entry (i j : Fin 2) := congrArg (fun A : HermitianMat (Fin 2) ℂ ↦ (A.mat i j).re) hc
  have h00 := entry 0 0
  have h11 := entry 1 1
  have h01 := entry 0 1
  simp only [trine, Fin.sum_univ_three, HermitianMat.mat_add, HermitianMat.mat_smul,
    HermitianMat.mat_zero, effect_mat, Matrix.add_apply, Matrix.smul_apply] at h00 h11 h01
  norm_num [Matrix.of_apply, Complex.smul_re, Complex.div_natCast_re] at h00 h11 h01
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have heq : c 1 = c 2 := by
    apply (mul_right_cancel₀ hs)
    linear_combination -6 * h01
  fin_cases k
  · change c 0 = 0
    linarith only [h00, h11]
  · change c 1 = 0
    linarith only [heq, h11]
  · change c 2 = 0
    linarith only [heq, h11]

example : (trine.mats 0).mat * (trine.mats 0).mat ≠ (trine.mats 0).mat ∧
    (trine.mats 0).mat * (trine.mats 1).mat ≠ 0 := by
  constructor <;> intro h <;> simp only [trine, effect_mat] at h <;>
    have h00 := congrFun₂ h 0 0 <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at h00

-- The three nonorthogonal rank-one effects give an extreme POVM without being projections.
example : trine.mats ∈ (Set.range (POVM.mats (X := Fin 3) (d := Fin 2))).extremePoints ℝ := by
  apply (trine.mem_extremePoints_iff_linearIndependent_of_rank_one _).mpr independent
  intro i
  have h := rank_one i
  rw [Matrix.rank_eq_finrank_range_toLin _ (PiLp.basisFun 2 ℂ (Fin 2))
    (PiLp.basisFun 2 ℂ (Fin 2))] at h
  exact h

end
end TrineTest

namespace OutcomeTests

open scoped ComplexOrder

private abbrev Effect := HermitianMat (Fin 1) ℂ

/-- A certain outcome and an impossible outcome, retaining both labels. -/
private def certain : POVM Bool (Fin 1) where
  mats i := if i then 1 else 0
  nonneg i := by cases i <;> simp
  normalized := by simp

-- The zero outcome cannot carry a perturbation, so padding does not destroy extremality.
example : certain.mats ∈ (Set.range (POVM.mats (X := Bool) (d := Fin 1))).extremePoints ℝ := by
  rw [certain.mem_extremePoints_iff_supported]
  intro D hs hsum
  have hs0 : (D false).support ≤ ⊥ := by simpa [certain] using hs false
  have hl : (D false).lin.toLinearMap = 0 := LinearMap.range_eq_bot.mp (le_antisymm hs0 bot_le)
  have h0 : D false = 0 := by
    apply HermitianMat.ext
    apply (Matrix.toEuclideanLin : Matrix (Fin 1) (Fin 1) ℂ ≃ₗ[ℂ] _).injective
    change (D false).mat.toEuclideanLin = (0 : Matrix (Fin 1) (Fin 1) ℂ).toEuclideanLin
    rw [map_zero]; exact hl
  rw [Fintype.sum_bool, h0, add_zero] at hsum
  funext i; cases i <;> assumption

/-- The fair classical coin: two identical nonzero effects on a line. -/
private noncomputable def fair : POVM Bool (Fin 1) where
  mats _ := (1/2 : ℝ) • (1 : Effect)
  nonneg _ := smul_nonneg (by norm_num) zero_le_one
  normalized := by rw [Fintype.sum_bool, ← add_smul]; norm_num

example : fair.mats ∉ (Set.range (POVM.mats (X := Bool) (d := Fin 1))).extremePoints ℝ := by
  intro h
  have h1 (i : Bool) : Module.finrank ℂ (fair.mats i).support = 1 := by
    rw [← HermitianMat.ker_orthogonal_eq_support]
    change Module.finrank ℂ (((1/2 : ℝ) • (1 : Effect)).kerᗮ) = 1
    rw [HermitianMat.ker_pos_smul _ (by norm_num), HermitianMat.ker_one]
    rw [Submodule.bot_orthogonal_eq_top, finrank_top, finrank_euclideanSpace_fin]
  have hi := ((fair.mem_extremePoints_iff_linearIndependent_of_rank_one h1).mp h).injective
  exact Bool.false_ne_true (hi (show fair.mats false = fair.mats true from rfl))

end OutcomeTests
