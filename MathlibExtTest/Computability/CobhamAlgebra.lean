/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CobhamAlgebra

/-!
# Tests for Cobham's function algebra

The smash function has the stated values, constants of every arity are in the class, and the
identity on one argument is the first projection.
-/

public section

open MathlibExt.Computability.Cobham

/-- `3 # 5 = 2 ^ (2 · 3) = 64`, since `|3| = 2` and `|5| = 3`. -/
example : smash 3 5 = 64 := by decide

/-- `0 # y = 1`, since `|0| = 0`. -/
example (y : ℕ) : smash 0 y = 1 := by simp [smash]

/-- The constant `0` of three arguments is in Cobham's class. -/
example : CobhamClass 3 fun _ => 0 := CobhamClass.const_zero 3

/-- The identity of one argument is a projection. -/
example : CobhamClass 1 fun x => x 0 := CobhamClass.proj 1 0

/-- Composing `s₁` with `s₀` gives `x ↦ 4x + 1`. -/
example : CobhamClass 1 fun x => 2 * (2 * x 0) + 1 :=
  CobhamClass.comp (fun y => 2 * y 0 + 1) (fun _ x => 2 * x 0) CobhamClass.succ₁
    fun _ => CobhamClass.succ₀
