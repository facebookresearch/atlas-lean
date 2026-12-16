/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FinCases

/-! # Two planar shears generate infinitely many directions -/

@[expose] public section

open scoped Matrix

namespace Matrix

private theorem transvection_one_pow_real (i j : Fin 2) (hij : i ≠ j) (n : ℕ) :
    transvection i j (1 : ℝ) ^ n = transvection i j (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, transvection_mul_transvection_same i j hij, Nat.cast_succ]

private theorem infinite_normalized_transvection_powers (i j : Fin 2) (hij : i ≠ j)
    (x : Fin 2 → ℝ) (hx : x j ≠ 0) :
    (Set.range fun n : ℕ ↦
      let y := (transvection i j (1 : ℝ) ^ n) *ᵥ x
      fun l ↦ y l / ‖WithLp.toLp 2 y‖).Infinite := by
  let y (n : ℕ) := (transvection i j (1 : ℝ) ^ n) *ᵥ x
  have hy (n : ℕ) : y n = x + ((n : ℝ) * x j) • Pi.single i (1 : ℝ) := by
    dsimp only [y]
    rw [transvection_one_pow_real i j hij]
    simp only [transvection, add_mulVec, one_mulVec, single_mulVec_eq]
  have hfixed (n : ℕ) : y n j = x j := by
    rw [hy]
    simp [hij]
  have hvar (n : ℕ) : y n i = x i + (n : ℝ) * x j := by
    rw [hy]
    simp
  have hnorm (n : ℕ) : ‖WithLp.toLp 2 (y n)‖ ≠ 0 := by
    rw [ne_eq, norm_eq_zero, WithLp.toLp_eq_zero]
    intro h
    apply hx
    rw [← hfixed n, h]
    rfl
  apply Set.infinite_range_of_injective
  intro m n h
  have hj := congrFun h j
  change y m j / ‖WithLp.toLp 2 (y m)‖ = y n j / ‖WithLp.toLp 2 (y n)‖ at hj
  rw [hfixed, hfixed] at hj
  have hn : ‖WithLp.toLp 2 (y m)‖ = ‖WithLp.toLp 2 (y n)‖ := by
    exact (mul_left_cancel₀ hx ((div_eq_div_iff (hnorm m) (hnorm n)).mp hj)).symm
  have hi := congrFun h i
  change y m i / ‖WithLp.toLp 2 (y m)‖ = y n i / ‖WithLp.toLp 2 (y n)‖ at hi
  rw [hn, div_left_inj₀ (hnorm n), hvar, hvar] at hi
  exact_mod_cast mul_right_cancel₀ hx (add_left_cancel hi)

private theorem infinite_image_of_transvection_powers
    (S : Submonoid (Matrix (Fin 2) (Fin 2) ℝ)) (i j : Fin 2) (hij : i ≠ j)
    (hT : transvection i j (1 : ℝ) ∈ S) (x : Fin 2 → ℝ) (hx : x j ≠ 0) :
    ((fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
      let y := A *ᵥ x
      fun l ↦ y l / ‖WithLp.toLp 2 y‖) '' (S : Set (Matrix (Fin 2) (Fin 2) ℝ))).Infinite := by
  apply (infinite_normalized_transvection_powers i j hij x hx).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨_, S.pow_mem hT n, rfl⟩

/-- **Two planar shears generate infinitely many directions.** Let $U$ and $L$ be the identity
matrices with an additional $1$ in the off-diagonal entries $(0,1)$ and $(1,0)$, respectively.
For every nonzero real column vector $x$ with two coordinates, the vectors $Px/\|Px\|_2$ for
finite products $P$ of $U$ and $L$ form an infinite set. The empty product is allowed;
normalization uses the Euclidean norm, even though the vectors are written as coordinate functions.

Source: [A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for
switched linear systems*
(arXiv:1504.03761v1, §3, Lemma 3 and equation (9), p. 12)][ahmadi2016lyapunov]. -/
theorem infinite_normalized_directions_planar_shears (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    let U : Matrix (Fin 2) (Fin 2) ℝ := transvection 0 1 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := transvection 1 0 1
    ((fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
      let y := A *ᵥ x
      fun i ↦ y i / ‖WithLp.toLp 2 y‖) ''
        (Submonoid.closure {U, L} : Set (Matrix (Fin 2) (Fin 2) ℝ))).Infinite := by
  intro U L
  by_cases h : x 1 = 0
  · have h0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      · exact h0
      · exact h
    exact infinite_image_of_transvection_powers _ 1 0 (by decide)
      (Submonoid.subset_closure (by simp [L])) x h0
  · exact infinite_image_of_transvection_powers _ 0 1 (by decide)
      (Submonoid.subset_closure (by simp [U])) x h

end Matrix
