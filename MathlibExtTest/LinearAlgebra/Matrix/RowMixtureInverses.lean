/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.RowMixtureInverses
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Set RowMixtureInverses

-- Jiří Lebl, Basic Analysis II, v6.3, §8.2, Exercise 8.2.10(a,b), p. 32, https://www.jirka.org/ra/.
-- Diagonal determinants and invariance under a change to a diagonalizing basis.
example {n : ℕ} (d : Fin n → ℝ) : (diagonal d).det = ∏ i, d i := det_diagonal

example {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (d : Fin n → ℝ)
    (h : B⁻¹ * A * B = diagonal d) : A.det = ∏ i, d i := by
  rw [← det_conj' hB A, h, det_diagonal]

-- Both I and −I have determinant one in dimension two. Choosing one row from each
-- gives determinant −1, so checking only the two synchronized selections is insufficient.
example : let A (i : Fin 2) (b : Bool) := if b then (1 : Matrix (Fin 2) (Fin 2) ℚ) i else
      (-1 : Matrix (Fin 2) (Fin 2) ℚ) i
    (pick A (fun _ => true)).det = 1 ∧ (pick A (fun _ => false)).det = 1 ∧
      ∃ w : Fin 2 → Bool → ℚ, (∀ i k, 0 ≤ w i k) ∧ (∀ i, ∑ k, w i k = 1) ∧ (mix A w).det = 0 := by
  intro A
  have hp : (pick A (fun _ => true)).det = 1 := by norm_num [pick, A, det_fin_two, one_apply]
  have hm : (pick A (fun _ => false)).det = 1 := by norm_num [pick, A, det_fin_two, one_apply]
  have hbad : (pick A (fun i => decide (i = 0))).det = -1 := by
    norm_num [pick, A, det_fin_two, one_apply]
  refine ⟨hp, hm, ?_⟩
  by_contra! hn
  rcases (regular_iff A).mp hn with h | h
  · have h' := h (fun i => decide (i = 0)); rw [hbad] at h'; norm_num at h'
  · have h' := h (fun _ => true); rw [hp] at h'; norm_num at h'

-- All pure determinants may be negative. The sign test then guarantees nonsingularity
-- for every convex choice of weights, including the endpoints.
example : let A (_ : Fin 1) (k : Bool) (_ : Fin 1) : ℚ := if k then -3 else -1
    ∀ w : Fin 1 → Bool → ℚ, (∀ i k, 0 ≤ w i k) → (∀ i, ∑ k, w i k = 1) →
      (mix A w).det ≠ 0 := by
  intro A; apply (regular_iff A).mpr; right; intro v
  rw [det_fin_one]; dsimp [pick, A]; split <;> norm_num

-- The matrix with a single entry halfway between 1 and 3 has inverse 1/2. Its pure inverses
-- get weights 1/4 and 3/4, not 1/2 each; the unadjusted mean of the inverses would be 2/3.
example : let A (_ : Fin 1) (k : Bool) (_ : Fin 1) : ℚ := if k then 3 else 1
    let w (_ : Fin 1) (_ : Bool) := (1/2 : ℚ)
    let M := mix A w
    let c (v : Fin 1 → Bool) := (∏ i, w i (v i)) * (pick A v).det / M.det
    c (fun _ => false) = 1/4 ∧ c (fun _ => true) = 3/4 ∧
      (∑ v, c v • (pick A v)⁻¹) = M⁻¹ ∧ M⁻¹ 0 0 = 1/2 ∧
      ((1/2 : ℚ) • (pick A (fun _ => false))⁻¹ + (1/2 : ℚ) • (pick A (fun _ => true))⁻¹) 0 0 =
        2/3 := by
  intro A w M c
  have h := inverse_weights A w (by intros; norm_num [w]) (by simp [w])
    (Or.inl fun v => by rw [det_fin_one]; dsimp [pick, A]; split <;> norm_num)
  refine ⟨?_, ?_, h.2.2.1, ?_, ?_⟩ <;>
    norm_num [c, M, Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_one, det_fin_one,
      A, w, mix, pick, Fintype.sum_bool]

-- With signed normalized weights the adjugate identity still works over ℤ; it uses no division.
example {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Bool → ι → ℤ) :
    let w (_ : ι) (k : Bool) : ℤ := if k then 2 else -1
    (mix A w).adjugate = ∑ v, (∏ i, w i (v i)) • (pick A v).adjugate := by
  intro w
  exact (det_adjugate A w (by intro i; norm_num [w, Fintype.sum_bool])).2
