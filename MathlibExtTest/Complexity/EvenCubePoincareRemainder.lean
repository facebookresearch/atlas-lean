/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EvenCubePoincareRemainder
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (h : ∀ x, f (fun i => !(x i)) = f x)
    (sat : boolTotalInfluence f = 2 * boolVariance f) (S : Finset (Fin n)) (above : 2 < S.card) :
    boolFourierCoeff n f S = 0 :=
  (even_cube_poincare_remainder f h).2.2.mp (sub_eq_zero.mpr sat) S above

/-- A character of even degree is unchanged by negating every bit. -/
private lemma cubeChi_even {n : ℕ} (T : Finset (Fin n)) (hT : Even T.card) (x : BoolCube n) :
    cubeChi n T (fun i => !(x i)) = cubeChi n T x := by
  simp only [cubeChi, cubeVal_not, prod_neg, hT.neg_one_pow, one_mul]

/-- Variance, total influence, remainder and mass above degree two of the character
`cubeChi 4 T`, read off from its Fourier coefficients. -/
private lemma cubeChi_values (T : Finset (Fin 4)) (hT : T.Nonempty) :
    boolVariance (cubeChi 4 T) = 1 ∧ boolTotalInfluence (cubeChi 4 T) = T.card ∧
      ∑ S ∈ (univ : Finset (Finset (Fin 4))).filter (fun S => 2 < S.card),
        boolFourierCoeff 4 (cubeChi 4 T) S ^ 2 = if 2 < T.card then 1 else 0 := by
  simp_rw [boolVariance_eq_sum_sq, boolTotalInfluence_eq_sum_card_mul_sq,
    boolFourierCoeff_cubeChi, ite_pow, one_pow, zero_pow two_ne_zero, mul_ite, mul_one,
    mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_ite_eq]; simp [hT]
  · rw [sum_ite_eq]; simp
  · rw [sum_ite_eq]; simp

/-- The degree-two character `x₀ x₁` has `(Var, I, D, mass above degree two) = (1, 2, 0, 0)`:
it attains the improved Poincaré bound `Var ≤ I / 2`, and the theorem's identity gives `D = 0`. -/
example :
    let f := cubeChi 4 {0, 1}
    boolVariance f = 1 ∧ boolTotalInfluence f = 2 ∧
      boolTotalInfluence f - 2 * boolVariance f = 0 ∧
      ∑ S ∈ (univ : Finset (Finset (Fin 4))).filter (fun S => 2 < S.card),
        boolFourierCoeff 4 f S ^ 2 = 0 := by
  intro f
  obtain ⟨hv, hi, hm⟩ := cubeChi_values {0, 1} (by simp)
  have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  obtain ⟨hD, -, -⟩ := even_cube_poincare_remainder f (cubeChi_even _ (by rw [hc]; decide))
  rw [hc] at hi hm
  refine ⟨hv, by simpa using hi, ?_, by simpa using hm⟩
  rw [hD]
  refine sum_eq_zero fun S hS => ?_
  have h0 : boolFourierCoeff 4 f S = 0 := by
    have : ({0, 1} : Finset (Fin 4)) ≠ S := by
      rintro rfl; simp [hc] at hS
    simp [f, boolFourierCoeff_cubeChi, this]
  simp [h0]

/-- The degree-four character `x₀ x₁ x₂ x₃` has `(Var, I, D, mass above degree two)` equal to
`(1, 4, 2, 1)`: the remainder is positive and the mass bound `2 · mass ≤ D` is an equality. -/
example :
    let f := cubeChi 4 univ
    let mass := ∑ S ∈ (univ : Finset (Finset (Fin 4))).filter (fun S => 2 < S.card),
      boolFourierCoeff 4 f S ^ 2
    boolVariance f = 1 ∧ boolTotalInfluence f = 4 ∧
      boolTotalInfluence f - 2 * boolVariance f = 2 ∧ mass = 1 ∧
      2 * mass = boolTotalInfluence f - 2 * boolVariance f := by
  intro f mass
  obtain ⟨hv, hi, hm⟩ := cubeChi_values univ univ_nonempty
  obtain ⟨hD, hle, -⟩ := even_cube_poincare_remainder f (cubeChi_even _ (by decide))
  simp only [card_univ, Fintype.card_fin] at hi hm
  have hD2 : boolTotalInfluence f - 2 * boolVariance f = 2 := by
    rw [hD, sum_eq_single_of_mem univ (by simp)]
    · simp [f]; norm_num
    · intro S _ hS
      simp [f, boolFourierCoeff_cubeChi, Ne.symm hS]
  have hm1 : mass = 1 := by simpa using hm
  refine ⟨hv, by simpa using hi, hD2, hm1, ?_⟩
  rw [hm1, hD2]; norm_num
