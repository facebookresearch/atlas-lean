/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.DeterminantLinearStatistic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

namespace Matrix.DetTraceTests

private abbrev K := ZMod 3
private abbrev N (δ b : K) := (Finset.univ.filter fun x : Fin 4 → K =>
  x 0 * x 3 - x 1 * x 2 = δ ∧ x 0 = b).card

-- U = diag(1,0): the statistic is the top-left entry. Enumerate all 81 matrices directly,
-- including the nonidentity determinant coset and both nonzero statistic values.
example : N 1 0 = 6 ∧ N 1 1 = 9 ∧ N 1 2 = 9 ∧ N 2 0 = 6 ∧ N 2 1 = 9 ∧ N 2 2 = 9 := by decide

-- For a rank-one coefficient in size two the product is empty and C = −3.
example (U : Matrix (Fin 2) (Fin 2) K) (hu : U.rank = 1) (δ : Kˣ) :
    (3 : ℤ) * Nat.card {A : Matrix (Fin 2) (Fin 2) K // A.det = δ ∧ (Uᵀ * A).trace = 0} =
      Nat.card (SpecialLinearGroup (Fin 2) K) - 6 := by
  have h := card_mul_natCard_det_tracePair U (by omega) δ 0
  simp only [hu, Nat.card_eq_fintype_card (α := K), ZMod.card] at h
  change _ = _ + (3 - 1) * ((-1 : ℤ)^1 * 3^1 * 1) at h
  linear_combination h

-- The zero statistic is allowed: in size one, determinant fixes the only entry.
example (δ : Kˣ) : Nat.card {A : Matrix (Fin 1) (Fin 1) K // A.det = δ ∧
    ((0 : Matrix (Fin 1) (Fin 1) K)ᵀ * A).trace = 1} = 0 := by
  have : IsEmpty {A : Matrix (Fin 1) (Fin 1) K // A.det = δ ∧
      ((0 : Matrix (Fin 1) (Fin 1) K)ᵀ * A).trace = 1} := ⟨fun A => by simpa using A.prop.2⟩
  exact Nat.card_of_isEmpty

end Matrix.DetTraceTests
