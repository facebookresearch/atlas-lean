/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.TwoSidedEquationCounts
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Matrix.TwoSidedEquationTests

private abbrev K := ZMod 2
private abbrev M := Matrix (Fin 2) (Fin 2) K
private def D : M := diagonal ![1, 0]

private theorem dr : D.rank = 1 := by rw [D, rank_diagonal]; decide

-- All sixteen binary matrices are included. A solution has top-left entry 1, so it is nonzero;
-- in size two it has the minimum rank one precisely when its determinant vanishes.
private def table (x : K × K × K × K) : M := !![x.1, x.2.1; x.2.2.1, x.2.2.2]
private def counts (singular : Bool) : ℕ :=
  (Finset.univ.filter fun x : K × K × K × K =>
    D * table x * D = D ∧ (singular = true → (table x).det = 0)).card

example : counts false = 8 ∧ counts true = 4 := by decide

example : Nat.card {X : M // D * X * D = D} = 8 ∧
    Nat.card {X : M // D * X * D = D ∧ X.rank = D.rank} = 4 := by
  have hd : D * 1 * D = D := by decide
  constructor
  · rw [natCard_mul_mul_eq, ite_eq_left ⟨le_rfl, le_rfl⟩, dr, ZMod.card]; decide
  · rw [natCard_mul_mul_eq_minRank K D D D ⟨1, hd⟩, dr, ZMod.card]; decide

end Matrix.TwoSidedEquationTests
