/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.EqPolynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-! Tests for the equality polynomial: its values on and off the Boolean cube, and the
interpolation identity, whose degree bound cannot be dropped. -/

namespace MvPolynomial

-- On Boolean points the equality polynomial is the indicator of `x = y`.
example : eval (Sum.elim ![1, 0] ![1, 0]) (eqPolynomial ℚ (Fin 2)) = 1 := by
  rw [eval_eqPolynomial_eq_ite (by decide) (by decide)]
  simp

example : eval (Sum.elim ![1, 0] ![0, 1]) (eqPolynomial ℚ (Fin 2)) = 0 := by
  rw [eval_eqPolynomial_eq_ite (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> simp)]
  simp [funext_iff, Fin.forall_fin_two]

-- Off the cube it takes other values: `(2·0 + (1 - 2)(1 - 0)) (3·1 + (1 - 3)(1 - 1)) = -3`.
example : eval (Sum.elim ![2, 3] ![0, 1]) (eqPolynomial ℚ (Fin 2)) = -3 := by
  rw [eval_eqPolynomial]
  norm_num [Fin.prod_univ_two]

-- Each variable has degree at most one.
example : (eqPolynomial ℚ (Fin 3)).degreeOf (Sum.inr 2) ≤ 1 := degreeOf_eqPolynomial_le_one _

-- The multilinear extension of the coordinate `b ↦ b₀` is `x₀`, so at every point `r`,
-- `r₀ = ∑_b eq(r, b) b₀`.
private theorem eval_X_zero (r : Fin 2 → ℚ) :
    r 0 = ∑ b : Fin 2 → Bool, eval (Sum.elim r fun i => bit ℚ (b i)) (eqPolynomial ℚ (Fin 2)) *
      bit ℚ (b 0) := by
  have h := eval_eq_sum_eval_eqPolynomial_mul (f := fun b => bit ℚ (b 0)) (P := X 0)
    (fun i => by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> subst h <;> simp [degreeOf_X])
    (fun b => by simp) r
  simpa using h

example : (3 : ℚ) = ∑ b : Fin 2 → Bool,
    eval (Sum.elim ![3, 7] fun i => bit ℚ (b i)) (eqPolynomial ℚ (Fin 2)) * bit ℚ (b 0) :=
  eval_X_zero ![3, 7]

-- The degree bound is needed: `x₀ ^ 2` agrees with `b ↦ b₀` on the cube, but at `(2, 0)` it is
-- `4`, while the sum is `2`.
example : eval ![2, 0] (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ≠
    ∑ b : Fin 2 → Bool, eval (Sum.elim ![2, 0] fun i => bit ℚ (b i)) (eqPolynomial ℚ (Fin 2)) *
      bit ℚ (b 0) := by
  rw [← eval_X_zero ![2, 0]]
  norm_num

-- A function on the cube has exactly one multilinear extension.
example (f : (Fin 3 → Bool) → ℚ) :
    ∃! P : MvPolynomial (Fin 3) ℚ,
      (∀ i, P.degreeOf i ≤ 1) ∧ ∀ b, eval (fun i => bit ℚ (b i)) P = f b :=
  existsUnique_degreeOf_le_one_eval_eq f

end MvPolynomial
