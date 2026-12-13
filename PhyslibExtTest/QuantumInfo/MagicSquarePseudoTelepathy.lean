/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.MagicSquarePseudoTelepathy
import Mathlib.Tactic.NormNum

noncomputable section

open Matrix MagicSquareGame Complex
open scoped Matrix Kronecker ComplexOrder

namespace MagicSquareExamples

/-- Alice plays the rows 110, 000, 000; Bob agrees except on the last cell. -/
private def tables : (Fin 3 → Bool × Bool × Bool) × (Fin 3 → Bool × Bool × Bool) :=
  (fun r ↦ if r = 0 then (true,true,false) else (false,false,false),
   fun c ↦ if c = 2 then (false,false,true) else (true,false,false))

-- The strategies actually lose only the bottom-right cell. They obey the requested parities
-- even on that cell, so the missing ninth win is an intersection disagreement.
example (r c : Fin 3) : winning r c (tables.1 r) (tables.2 c) ↔ (r,c) ≠ (2,2) := by
  fin_cases r <;> fin_cases c <;> norm_num [winning, tables]

-- The bottom-right observable is Y⊗Y. Its two anti-diagonal coherences have opposite signs.
example : pauliSquare 2 2 (0,0) (1,1) = -1 ∧ pauliSquare 2 2 (0,1) (1,0) = 1 := by
  norm_num [pauliSquare, PauliMatrix.pauliMatrix]

-- An odd Alice answer is impossible even when the shared cell agrees. With both parities
-- correct, a disagreement also has zero Born probability.
example : outcomeMass 0 0 (true,false,false) (true,false,false) = 0 ∧
    outcomeMass 0 0 (false,false,false) (true,false,false) = 0 := by
  have bad := (perfect_strategy 0 0).2.2.1
  constructor <;> apply bad <;> norm_num [winning]

-- For these legal, agreeing answers, the overlap of the row and column eigenspaces has
-- squared Hilbert–Schmidt norm 1/2. The joint probability on two Bell pairs is 1/8.
example : outcomeMass 0 0 (false,false,false) (false,false,true) = 1/8 := by
  rw [((perfect_strategy 0 0).1 _ _).2]
  norm_num [lineProjector, pauliSquare, PauliMatrix.pauliMatrix, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, Complex.normSq_apply]

end MagicSquareExamples
