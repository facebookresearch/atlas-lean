/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.ProjectionDistanceInterval
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Intermediate distances for a non-self-adjoint idempotent

Two projections of different ranks have distances one and two from the same non-Hermitian
idempotent. The interval theorem supplies a projection at distance $3/2$. In dimension one,
the zero and identity idempotents instead have only distances zero and one.
-/

open Matrix Complex Finset
open scoped Matrix.Norms.Frobenius
namespace Matrix.ProjectionDistance.Examples

private abbrev F := Fin 3
private def Q : Matrix F F ℂ := !![1, I, 0; 0, 0, 0; 0, 0, 0]
private def P : Matrix F F ℂ := diagonal ![1, 0, 0]
private def S : Matrix F F ℂ := diagonal ![0, 1, 1]
private lemma idem : Q * Q = Q := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_three]
private lemma nonself : ¬Q.IsHermitian := by
  intro he; have e := he.apply (0 : F) 1; norm_num [Q] at e; exact I_ne_zero e.symm
private lemma q0 : Q ≠ 0 := by
  intro he; exact one_ne_zero (congrArg (fun A : Matrix F F ℂ ↦ A 0 0) he)
private lemma q1 : Q ≠ 1 := by
  intro he; have e := congrArg (fun A : Matrix F F ℂ ↦ A 1 1) he; norm_num [Q] at e
private lemma props : (Pᴴ = P ∧ P * P = P) ∧ (Sᴴ = S ∧ S * S = S) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [P, S, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
private lemma sqF (A : Matrix F F ℂ) : ‖A‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (A i j) := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Complex.sq_norm]
  · apply sum_nonneg; intro i _; apply sum_nonneg; intro j _
    exact Real.rpow_nonneg (norm_nonneg (A i j)) _
private lemma ends : ‖P - Q‖ = 1 ∧ ‖S - Q‖ = 2 := by
  have h₁ : ‖P - Q‖ ^ 2 = 1 := by
    rw [sqF]; norm_num [P, Q, Matrix.sub_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
  have h₂ : ‖S - Q‖ ^ 2 = 4 := by
    rw [sqF]; norm_num [S, Q, Matrix.sub_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
  constructor <;> nlinarith [norm_nonneg (P - Q), norm_nonneg (S - Q)]

example : ∃ T : Matrix F F ℂ, Tᴴ = T ∧ T * T = T ∧ ‖T - Q‖ = 3 / 2 := by
  let R := {t : ℝ | ∃ T : Matrix F F ℂ, Tᴴ = T ∧ T * T = T ∧ ‖T - Q‖ = t}
  have eq : R = Set.Icc (sInf R) (sSup R) := distance_range_eq_Icc Q idem q0 q1
  have ha : (1 : ℝ) ∈ R := ⟨P, props.1.1, props.1.2, ends.1⟩
  have hb : (2 : ℝ) ∈ R := ⟨S, props.2.1, props.2.2, ends.2⟩
  rw [eq] at ha hb
  change (3 / 2 : ℝ) ∈ R; rw [eq]
  exact ⟨ha.1.trans (by norm_num), le_trans (by norm_num) hb.2⟩

private abbrev One := Matrix (Fin 1) (Fin 1) ℂ
private lemma scalar_proj {A : One} (ha : A * A = A) : A = 0 ∨ A = 1 := by
  have h := congrArg (fun M : One ↦ M 0 0) ha
  have h' : A 0 0 * A 0 0 = A 0 0 := by simpa [Matrix.mul_apply] using h
  have hz : A 0 0 * (A 0 0 - 1) = 0 := by rw [mul_sub, h', mul_one, sub_self]
  rcases mul_eq_zero.mp hz with z | z
  · left; ext i j; fin_cases i; fin_cases j; exact z
  · right; ext i j; fin_cases i; fin_cases j; simpa using sub_eq_zero.mp z
private lemma one_norm : ‖(1 : One)‖ = 1 := by simp [frobenius_norm_def]
private lemma no_half (Q₁ : One) (h : Q₁ = 0 ∨ Q₁ = 1) :
    ¬∃ T : One, Tᴴ = T ∧ T * T = T ∧ ‖T - Q₁‖ = 1 / 2 := by
  rintro ⟨T, _, ht, e⟩; rcases scalar_proj ht with rfl | rfl <;> rcases h with rfl | rfl <;>
    norm_num [one_norm] at e

end Matrix.ProjectionDistance.Examples
