/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.FoldedReedSolomon
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

namespace Cslib.CodingTheory.FoldedReedSolomon

open Polynomial Module

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def generator : (ZMod 5)ˣ := Units.mk0 2 (by decide)

private def starts (i : Fin 2) : (ZMod 5)ˣ := generator ^ (2 * (i : ℕ))

-- The two blocks of evaluation points are (1, 2) and (4, 3), not (1, 4) and (2, 3).
example : foldedEncode generator starts (X + 1) = ![![2, 3], ![0, 4]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rw [foldedEncode_apply] <;>
    simp only [eval_add, eval_X, eval_one] <;> decide +kernel

private theorem starts_distinct : Function.Injective (foldedPoints (s := 2) generator starts) := by
  decide +kernel

-- Two dimension units in four scalar positions have rate one half, not one.
example : (finrank (ZMod 5) (foldedLinearCode generator starts 2 2) : ℚ) / 4 = 1 / 2 := by
  exact (foldedRate_eq (k := 2) starts_distinct (by decide)).trans (by decide +kernel)

end Cslib.CodingTheory.FoldedReedSolomon
