/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeBitSeparableFit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (u v : BoolCube n → ℝ) (orth : (𝔼 x,u x*v x)=0)
    (units : (𝔼 x,u x^2)=1 ∧ (𝔼 x,v x^2)=1) (a b : ℝ) (norm : a^2+b^2=1) (f : BoolCube n → ℝ) :
    1 ≤ 𝔼 x,((u x-a*f x)^2+(v x-b*f x)^2) := by
  have le := (cube_bit_separable_fit u v).2.2 ⟨a,b,f,norm,rfl⟩
  norm_num [units.1,units.2,orth] at le; exact le
