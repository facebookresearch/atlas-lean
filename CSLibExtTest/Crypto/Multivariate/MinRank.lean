/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Multivariate.MinRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Tests for the MinRank problem

Over the field with two elements, an inhomogeneous instance with a solution, a homogeneous instance
without one, and the solution seen as a common zero of the minors.
-/

namespace CSLibExtTest.Crypto.Multivariate.MinRank

open Cslib.Crypto.Multivariate

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Over the field with two elements, $I_2 + 1 \cdot I_2 = 0$, so $x = 1$ solves inhomogeneous
MinRank with $M_0 = M_1 = I_2$ and $r = 0$. -/
theorem one_mem_inhomogeneousSolutions :
    (fun _ => 1 : Fin 1 → ZMod 2) ∈
      inhomogeneousSolutions (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) (fun _ => 1) 0 := by
  have h : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) + ∑ i : Fin 1,
      (fun _ => (1 : ZMod 2)) i • (fun _ => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) i = 0 := by
    rw [Fin.sum_univ_one, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  simp only [inhomogeneousSolutions, Set.mem_ofPred_eq, h, Matrix.rank_zero, le_refl]

example : InhomogeneousMinRank (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) (fun _ : Fin 1 => 1) 0 :=
  ⟨_, one_mem_inhomogeneousSolutions⟩

/-- The same solution is a common zero of the $1 \times 1$ minors of $I_2 + x_1 I_2$. -/
example : (fun _ => 1 : Fin 1 → ZMod 2) ∈ MvPolynomial.zeroLocus (ZMod 2)
    (minorIdeal (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) (fun _ : Fin 1 => 1) 0) := by
  rw [← inhomogeneousSolutions_eq_zeroLocus]
  exact one_mem_inhomogeneousSolutions

/-- The only nonzero multiple of $I_2$ over the field with two elements is $I_2$, of rank $2$, so
homogeneous MinRank with $M_1 = I_2$ and $r = 1$ has no solution. -/
example : ¬ HomogeneousMinRank (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) 1 := by
  rintro ⟨x, hx, hr⟩
  have hx0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
  have h1 : x 0 = 1 := by
    have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact key _ hx0
  rw [Fin.sum_univ_one, h1, one_smul, Matrix.rank_one, Fintype.card_fin] at hr
  omega

end CSLibExtTest.Crypto.Multivariate.MinRank
