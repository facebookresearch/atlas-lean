/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.BalancedRealizationLP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Examples of the LP for balanced realizations -/

namespace DomainsTest.Biology.Dynamics.BalancedRealizationLP

open Domains.Biology.Dynamics.BalancedRealizationLP Matrix Finset

-- A unit reversible pair is balanced. Summing *all* unsigned entries and then
-- subtracting the diagonal once instead incorrectly gives a residual of one.
example : let y : Fin 2 × Fin 2 → ℝ := fun _ => 1
    let w : Fin 2 → ℝ := fun _ => 1
    complexMatrix w *ᵥ y = 0 ∧
      (∀ i, (∑ j, y (i, j) * w j) - y (i, i) * w i = 1) := by
  dsimp only
  constructor
  · funext i
    apply (complexRow_iff _ _ _).mpr
    fin_cases i <;> norm_num
  · intro i
    norm_num [Fin.sum_univ_two]

-- At x = 2, the weights of complexes 0 and X are 1 and 2, not both 1.
example : let Y : Matrix (Fin 1) (Fin 2) ℕ := !![0, 1]
    let M : Matrix (Fin 1) (Fin 2) ℝ := !![2, -1]
    let x : Fin 1 → ℝ := fun _ => 2
    ∃ y : Fin 2 × Fin 2 → ℝ, 0 ≤ y ∧ dynamicsMatrix Y *ᵥ y = dynamicsRhs M ∧
      detailedMatrix (activity Y x) *ᵥ y = 0 := by
  dsimp only
  apply (exists_detailedBalanced_iff _ _ (fun _ => by norm_num)).mp
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 2, -1]
  refine ⟨K, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j <;> norm_num [K, Matrix.mul_apply, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [K, Fin.sum_univ_two]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [K] at *
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [K]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K, activity, Domains.Biology.Dynamics.ComplexDetailedBalance.monomial_eq_prod]

/-- The symmetric block on complexes `0, X, 2X` with direct end-to-end rate `t`,
and both adjacent rates `2 - 2t`.

Sources: An exact example derived here, illustrating Szederkényi–Hangos, §4.1. -/
private def family (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t - 2, 2 - 2 * t, t; 2 - 2 * t, 4 * t - 4, 2 - 2 * t; t, 2 - 2 * t, t - 2]

-- Every t in the unit interval realizes the *same* polynomial 2 - 2x², and conversely
-- these exhaust the detailed-balanced matrices on these complexes at x = 1.
private theorem family_iff (K : Matrix (Fin 3) (Fin 3) ℝ) :
    Realizes (!![0, 1, 2] : Matrix (Fin 1) (Fin 3) ℕ) !![2, 0, -2] K ∧ Kᵀ = K ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, K = family t := by
  constructor
  · rintro ⟨⟨hm, hz, hn⟩, hsym⟩
    have hmat (j : Fin 3) := congrFun (congrFun hm 0) j
    have hpair (i j : Fin 3) := congrFun (congrFun hsym i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply] at hmat
    simp only [Fin.sum_univ_three] at hz
    simp only [Matrix.transpose_apply] at hpair
    have h0 := hmat 0
    have h1 := hmat 1
    have h2 := hmat 2
    norm_num at h0 h1 h2
    have h01 := hpair 0 1
    have h02 := hpair 0 2
    have h12 := hpair 1 2
    have c0 := hz 0
    have c1 := hz 1
    have c2 := hz 2
    refine ⟨K 2 0, ⟨hn 2 0 (by decide), ?_⟩, ?_⟩
    · linarith [hn 1 0 (by decide)]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [family] <;> linarith
  · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · ext i j
      fin_cases i
      fin_cases j <;> norm_num [family, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
    · intro j
      fin_cases j <;> norm_num [family, Fin.sum_univ_three] <;> linarith
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [family] at * <;> linarith
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl

-- The sum of all directed off-diagonal rates is a linear objective. Its minimum
-- and maximum pick different supports: the direct edge at t = 1, the path at t = 0.
example : let feasible := {K : Matrix (Fin 3) (Fin 3) ℝ |
      Realizes (!![0, 1, 2] : Matrix (Fin 1) (Fin 3) ℕ) !![2, 0, -2] K ∧ Kᵀ = K}
    let total := fun K : Matrix (Fin 3) (Fin 3) ℝ =>
      K 0 1 + K 1 0 + K 0 2 + K 2 0 + K 1 2 + K 2 1
    IsLeast (total '' feasible) 2 ∧ IsGreatest (total '' feasible) 8 ∧
      (family 0) 0 2 = 0 ∧ 0 < (family 1) 0 2 := by
  dsimp only
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := (family_iff (family t)).mpr ⟨t, ht, rfl⟩
  have hbound (K : Matrix (Fin 3) (Fin 3) ℝ)
      (h : Realizes (!![0, 1, 2] : Matrix (Fin 1) (Fin 3) ℕ) !![2, 0, -2] K ∧ Kᵀ = K) :
      let v := K 0 1 + K 1 0 + K 0 2 + K 2 0 + K 1 2 + K 2 1
      2 ≤ v ∧ v ≤ 8 := by
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := (family_iff K).mp h
    norm_num [family]
    constructor <;> linarith
  exact ⟨⟨⟨family 1, hm 1 (by constructor <;> norm_num), by norm_num [family]⟩,
      fun _ ⟨K, h, hv⟩ => hv ▸ (hbound K h).1⟩,
    ⟨⟨family 0, hm 0 (by constructor <;> norm_num), by norm_num [family]⟩,
      fun _ ⟨K, h, hv⟩ => hv ▸ (hbound K h).2⟩, by norm_num [family], by norm_num [family]⟩

-- No slack-zero optimum on the impossible row 0 = 1, although phase one can start.
example : ¬ ∃ y : Fin 1 → ℝ, 0 ≤ y ∧ (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y = 1 := by
  rintro ⟨y, _, h⟩
  simpa using congrFun h 0

end DomainsTest.Biology.Dynamics.BalancedRealizationLP
