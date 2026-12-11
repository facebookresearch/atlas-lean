/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeBitAdditiveUniformFit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (u v a b : BoolCube n → ℝ) (ha : ∀ x,0<a x) (hb : ∀ x,0<b x)
    (x y : BoolCube n) (ne : v x-u x≠v y-u y) :
    ¬∃ (g : BoolCube n → ℝ) (d : ℝ),∀ z,|g z-u z|≤0*a z ∧ |g z+d-v z|≤0*b z := by
  obtain ⟨_,_,_,angles⟩ := cube_bit_additive_uniform_fit u v a b ha hb
  rintro ⟨g,d,exactFit⟩; have pin := ((angles 0 le_rfl).1 d).mp ⟨g,exactFit⟩
  have X := pin x; have Y := pin y; simp only [zero_mul,abs_nonpos_iff,sub_eq_zero] at X Y
  exact ne (X.symm.trans Y)
