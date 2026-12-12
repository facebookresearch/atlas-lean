/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Realization.Minimal
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Small Markov sequences separating state dimension, reachability, and observability -/

open Matrix ControlTheory.MarkovRealization MathlibExt.Analysis.Control

private def empty : Triple ℝ 0 1 1 := ⟨0, 0, 0⟩

private def oneState : Triple ℝ 1 1 1 := ⟨!![2], !![3], !![5]⟩

private def delayed : Triple ℝ 2 1 1 := ⟨!![0, 0; 1, 0], !![1; 0], !![0, 1]⟩

private def unreachable : Triple ℝ 2 1 1 := ⟨0, !![1; 0], !![1, 0]⟩

-- Dimension zero is not rejected as an invalid realization.
example : empty.Realizes 0 ∧ empty.Canonical := by
  refine ⟨empty.markov_zero_state, empty.minimal_iff_canonical.mp ?_⟩
  intro k _ _
  exact Nat.zero_le k

-- The zero-based exponent counts the number of state transitions after the initial impulse.
example : oneState.markov 0 0 0 = 15 ∧ oneState.markov 1 0 0 = 30 := by
  norm_num [oneState, Triple.markov, Matrix.mul_apply]

-- A nonzero one-state realization cannot be reduced to the empty state space.
example : oneState.Canonical := by
  apply oneState.minimal_iff_canonical.mp
  intro k U hU
  by_cases hk : k = 0
  · subst k
    rw [U.markov_zero_state] at hU
    have h := congrFun (congrFun (congrFun hU 0) 0) 0
    norm_num [Triple.markov, oneState, Matrix.mul_apply] at h
  · omega

-- The sole block of O₁R₁ is zero; the sole block of O₁AR₁ is the delayed nonzero response.
example : (delayed.observability 1 * reachabilityMatrix delayed.A delayed.B 1) (0, 0) (0, 0) = 0 ∧
    (delayed.observability 1 * delayed.A * reachabilityMatrix delayed.A delayed.B 1)
      (0, 0) (0, 0) = 1 := by
  constructor
  · rw [delayed.hankel_factor 1 1]
    norm_num [hankel, Triple.markov, delayed, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [delayed.hankel_shift 1 1]
    change hankel delayed.markov 2 1 (1, 0) (0, 0) = 1
    norm_num [hankel, Triple.markov, delayed, Matrix.mul_apply, Fin.sum_univ_two]

-- The two-block Hankel matrix swaps the two coordinates, so no smaller triple can realize it.
example : delayed.Minimal := by
  let H := hankel delayed.markov 2 2
  have swap_sq : H * H = 1 := by
    have ends : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    have oneIndex : ∀ i : Fin 1, i = 0 := by decide
    apply Matrix.ext
    rintro ⟨i, a⟩ ⟨j, b⟩
    rw [oneIndex a, oneIndex b]
    rcases ends i with rfl | rfl <;> rcases ends j with rfl | rfl <;>
      norm_num [H, hankel, Triple.markov, delayed, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, pow_succ]
  have onto : Function.Surjective H.mulVec := fun y =>
    ⟨H *ᵥ y, by rw [mulVec_mulVec, swap_sq, one_mulVec]⟩
  have hr : H.rank = 2 := by
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp onto
  intro k U hU
  have hu := U.hankel_rank_le 2 2
  rw [hU] at hu
  exact hr ▸ hu

private theorem reach_rank_ne : (reachabilityMatrix unreachable.A unreachable.B 2).rank ≠ 2 := by
  intro h
  have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (show (reachabilityMatrix unreachable.A unreachable.B 2).rank = Fintype.card (Fin 2) by
      simpa using h)
  obtain ⟨x, hx⟩ := hs ![0, 1]
  have hz := congrFun hx 1
  norm_num [Matrix.mulVec, dotProduct, reachabilityMatrix, unreachable, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at hz

-- Exercise the reachable restriction on a concrete system with nonzero Markov response.
example : ∃ k < 2, ∃ U : Triple ℝ k 1 1, U.markov = unreachable.markov :=
  unreachable.exists_smaller_of_not_reachable reach_rank_ne

-- The dual route reduces unobservability without rejecting the nonzero response.
example : ∃ k < 2, ∃ U : Triple ℝ k 1 1, U.markov = unreachable.dual.markov := by
  apply unreachable.dual.exists_smaller_of_not_observable
  simpa only [Triple.observability, Triple.dual, transpose_transpose, rank_transpose] using
    reach_rank_ne

-- For an observed reachable state the finite Hankel rank certifies the minimum dimension.
example (h : oneState.Canonical) : (hankel oneState.markov 2 3).rank = 1 :=
  Triple.hankel_rank_of_canonical h 2 3 (by decide) (by decide)

-- The existence clause applies to a delayed impulse sequence, not only to constant parameters.
example : ∃ n, ∃ T : Triple ℝ n 1 1, T.Realizes delayed.markov ∧ T.Canonical :=
  (minimal_realizations_are_canonical delayed.markov).1 ⟨2, delayed, rfl⟩
