/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.GolubPereyra
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

-- This outer product has rank one while its row and column spaces both turn. At zero both
-- projector correction terms are needed: the ordinary inverse differentiation term vanishes.
example : HasDerivAt (fun t : ℝ ↦ (vecMulVec (![1, t] : Fin 2 → ℝ)
    (![1, 2 * t, 0] : Fin 3 → ℝ)).moorePenrose) (!![0, 1; 2, 0; 0, 0]) 0 := by
  let A (t : ℝ) := vecMulVec (![1, t] : Fin 2 → ℝ) (![1, 2 * t, 0] : Fin 3 → ℝ)
  let E : Matrix (Fin 2) (Fin 3) ℝ := !![0, 2, 0; 1, 0, 0]
  let P : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 0]
  have ha : HasDerivAt A E 0 := by
    apply hasDerivAt_pi.mpr; intro i; apply hasDerivAt_pi.mpr; intro j
    have du (i : Fin 2) : HasDerivAt (fun t : ℝ ↦ (![1, t] : Fin 2 → ℝ) i) (![0, 1] i) 0 := by
      fin_cases i
      · exact hasDerivAt_const ..
      · exact hasDerivAt_id ..
    have dv (j : Fin 3) : HasDerivAt (fun t : ℝ ↦ (![1, 2 * t, 0] : Fin 3 → ℝ) j) (![0, 2, 0] j) 0 := by
      fin_cases j
      · exact hasDerivAt_const ..
      · simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
      · exact hasDerivAt_const ..
    convert (du i).mul (dv j) using 1
    · rfl
    · fin_cases i <;> fin_cases j <;> norm_num [E]
  have rank (t : ℝ) : (A t).rank = 1 := by
    have upper : (A t).rank ≤ 1 := rank_vecMulVec_le ..
    have lower : 0 < (A t).rank := by
      change 0 < Module.finrank ℝ (LinearMap.range (A t).mulVecLin)
      apply Module.finrank_pos_iff.mpr
      apply nontrivial_of_ne (⟨(A t).col 0, by
        rw [range_mulVecLin]; exact Submodule.subset_span (Set.mem_range_self _)⟩ :
          LinearMap.range (A t).mulVecLin) 0
      intro eq; have h := congrArg (fun v : LinearMap.range (A t).mulVecLin ↦ v.val 0) eq
      norm_num [A, Matrix.col, vecMulVec_apply] at h
    omega
  have mp : (A 0).moorePenrose = P := by
    symm; apply IsMoorePenroseInverse.eq_moorePenrose
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ] <;>
      norm_num [A, P, vecMulVec_apply]
  have h := hasDerivAt_moorePenrose_of_locallyConstant_rank ha
    (Eventually.of_forall fun y ↦ (rank y).trans (rank 0).symm)
  simp only [mp] at h
  convert h using 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, transpose_apply,
      Matrix.neg_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
    norm_num [A, P, E, vecMulVec_apply]

example (t : ℝ) : (diagonal (fun _ : Fin 1 ↦ t)).rank = if t = 0 then 0 else 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [ite_eq_right ht, rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (by simp [ht]))]
    rfl

-- A smooth scalar path jumps from rank zero to rank one. On the punctured neighborhood
-- the product of the matrix and its pseudoinverse is one, whereas at zero it is zero.
example : ¬ DifferentiableAt ℝ
    (fun t : ℝ ↦ (diagonal (fun _ : Fin 1 ↦ t)).moorePenrose) 0 := by
  let A (t : ℝ) := diagonal (fun _ : Fin 1 ↦ t)
  intro hd
  have ha : Continuous A := continuous_matrix fun i j ↦ by
    simp only [A, show i = j from Subsingleton.elim .., diagonal_apply_eq]
    fun_prop
  have hp : ContinuousAt (fun t ↦ (A t).moorePenrose) 0 := hd.continuousAt
  have mul : ContinuousAt (fun t ↦ A t * (A t).moorePenrose) 0 := ha.continuousAt.mul hp
  have eq : (fun t ↦ A t * (A t).moorePenrose) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ ↦ 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have nz : t ≠ 0 := ht
    have u : IsUnit (A t).det := by simp [A, nz]
    rw [moorePenrose_eq_inv_of_isUnit ((isUnit_iff_isUnit_det _).mpr u), mul_nonsing_inv _ u]
  have h := tendsto_nhds_unique_of_eventuallyEq (mul.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds eq
  have z := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
  norm_num [A] at z
