/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PowApplyPos
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for positive entries of the powers of a nonnegative matrix

* Over `ℤ`, the directed cycle `0 → 1 → 2 → 0`: the path `0 → 1 → 2` gives a power with a
  positive `(0, 2)` entry, and indeed `(M ^ 2) 0 2 = 1`.
* Over `ℝ`, the stochastic matrix `!![1/2, 1/2; 0, 1]`, in which state `1` reaches only itself:
  no power has a positive `(1, 0)` entry.
-/

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.PowApplyPos

/-! ### A directed cycle over `ℤ` -/

private def cycle : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

private theorem cycle_nonneg (i j : Fin 3) : 0 ≤ cycle i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The path `0 → 1 → 2` of the cycle gives a power with a positive `(0, 2)` entry. -/
example : ∃ n, 0 < (cycle ^ n) 0 2 :=
  (exists_pow_apply_pos_iff_reflTransGen cycle_nonneg 0 2).2
    ((Relation.ReflTransGen.single (b := 1) (by decide)).tail (by decide))

/-- The square of the cycle has `(0, 2)` entry `1`. -/
example : (cycle ^ 2) 0 2 = 1 := by
  simp [sq, Matrix.mul_apply, Fin.sum_univ_three, cycle]

/-! ### An absorbing state over `ℝ` -/

private noncomputable def absorbedChain : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 0, 1]

/-- In `absorbedChain` state `1` is absorbing: no power has a positive `(1, 0)` entry. -/
example : ¬ ∃ n, 0 < (absorbedChain ^ n) 1 0 := by
  rw [exists_pow_apply_pos_iff_reflTransGen (fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [absorbedChain])]
  intro h
  have key : ∀ b, Relation.ReflTransGen (fun a b => 0 < absorbedChain a b) 1 b → b = 1 := by
    intro b hb
    induction hb with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih
      fin_cases c
      · norm_num [absorbedChain] at hbc
      · rfl
  exact absurd (key 0 h) (by decide)

end MathlibExtTest.LinearAlgebra.Matrix.PowApplyPos
