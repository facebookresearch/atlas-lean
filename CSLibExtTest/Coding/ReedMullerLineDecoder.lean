/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedMullerLineDecoder
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open Polynomial Cslib.CodingTheory.ReedMuller

namespace CSLibExtTest.Coding.ReedMullerLineDecoder

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

-- Over `ZMod 5`, with the nodes `1` and `2`, the line decoder returns `p x` for the
-- degree-one word `p y = 3 y₀ + 2`, at every point `x` and in every direction `v`.
example (x v : Fin 1 → ZMod 5) :
    lineDecode ![(1 : ZMod 5), 2] (fun y : Fin 1 → ZMod 5 => 3 * y 0 + 2) x v = 3 * x 0 + 2 := by
  have hinterp : C (3 * v 0) * X + C (3 * x 0 + 2) =
      lineInterpolant ![(1 : ZMod 5), 2] (fun y : Fin 1 → ZMod 5 => 3 * y 0 + 2) x v := by
    unfold lineInterpolant
    refine Lagrange.eq_interpolate_of_eval_eq _ ?_ ?_ ?_
    · exact (by decide : Function.Injective ![(1 : ZMod 5), 2]).injOn
    · exact degree_linear_lt.trans_eq (by simp)
    · intro i _
      fin_cases i <;> simp <;> ring
  unfold lineDecode
  rw [← hinterp]
  simp

end CSLibExtTest.Coding.ReedMullerLineDecoder
