/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Ternary quadratic forms over finite fields of odd order

Over a finite field of odd characteristic, every quadratic form in three variables vanishes at a
nonzero vector. Sutherland's Theorem 3.4 gives the projective formulation for conics. Both results
here also include the zero form.

## References

* A. V. Sutherland, *18.782 Introduction to Arithmetic Geometry*, Fall 2013, Lecture 3
  (12 September 2013), Theorem 3.4 and its proof, MIT OpenCourseWare,
  https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/.
-/

@[expose] public section

open Polynomial

namespace FiniteField

variable {F : Type*} [Field F] [Finite F]

/-- **Diagonal ternary quadratic forms are isotropic over finite fields of odd order.**
Let $F$ be a finite field of odd characteristic and $a, b, c \in F$. Then there are
$x, y, z \in F$, not all zero, with $ax^2 + by^2 + cz^2 = 0$.

Source: A. V. Sutherland, *18.782 Introduction to Arithmetic Geometry*, Lecture 3, proof of
Theorem 3.4. -/
theorem exists_mul_sq_add_mul_sq_add_mul_sq_eq_zero (hF : ringChar F ≠ 2) (a b c : F) :
    ∃ x y z : F, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0 := by
  cases nonempty_fintype F
  by_cases ha : a = 0
  · exact ⟨1, 0, 0, by simp, by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨0, 1, 0, by simp, by simp [hb]⟩
  have hf : degree (C a * X ^ 2) = 2 := degree_C_mul_X_pow 2 ha
  have hg : degree (C b * X ^ 2 + C c) = 2 := by
    rw [degree_add_C (by rw [degree_C_mul_X_pow 2 hb]; norm_num), degree_C_mul_X_pow 2 hb]
    rfl
  obtain ⟨x, y, hxy⟩ := exists_root_sum_quadratic hf hg (odd_card_of_char_ne_two hF)
  refine ⟨x, y, 1, by simp, ?_⟩
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add] at hxy
  linear_combination hxy

end FiniteField

namespace QuadraticForm

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- **Ternary quadratic forms are isotropic over finite fields of odd order.**
Let $F$ be a finite field of odd characteristic and $Q$ a quadratic form on a vector space $V$ of
dimension $3$ over $F$.
Then $Q$ is not anisotropic: $Q(v) = 0$ for some nonzero $v \in V$.

Source: A. V. Sutherland, *18.782 Introduction to Arithmetic Geometry*, Lecture 3,
Theorem 3.4. -/
theorem not_anisotropic_of_finrank_eq_three (hF : ringChar F ≠ 2) (Q : QuadraticForm F V)
    (hV : Module.finrank F V = 3) : ¬ Q.Anisotropic := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  have : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  suffices h : ∀ {n : ℕ} (_ : n = 3) (w : Fin n → F),
      ¬ (QuadraticMap.weightedSumSquares F w : QuadraticForm F (Fin n → F)).Anisotropic by
    intro hQ
    apply h hV w
    intro x hx
    have h0 : e.symm x = 0 := hQ _ (by rw [e.symm.map_app]; exact hx)
    simpa using congrArg e h0
  intro n hn w
  subst hn
  obtain ⟨x, y, z, hne, hxyz⟩ :=
    FiniteField.exists_mul_sq_add_mul_sq_add_mul_sq_eq_zero hF (w 0) (w 1) (w 2)
  rw [QuadraticMap.not_anisotropic_iff_exists]
  refine ⟨![x, y, z], fun h => hne ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 2
  · rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    linear_combination hxyz

end QuadraticForm
