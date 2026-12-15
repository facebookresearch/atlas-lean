/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteField.PowerFibers
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

-- In F₇, the character sum at zero counts one root; the cubic map misses two.
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
example : (∑ᶠ χ : {χ : MulChar (ZMod 7) ℂ // χ ^ 3 = 1}, χ.val.jacobiValue 0) = 1 := by
  rw [← FiniteField.card_pow_fiber_eq_sum_mulChar ℂ (by decide : 3 ≠ 0)]
  rw [Nat.card_eq_fintype_card, show Fintype.card {x : ZMod 7 // x ^ 3 = 0} = 1 by decide]
  norm_num

example : (∑ᶠ χ : {χ : MulChar (ZMod 7) ℂ // χ ^ 3 = 1}, χ.val.jacobiValue 2) = 0 := by
  rw [← FiniteField.card_pow_fiber_eq_sum_mulChar ℂ (by decide : 3 ≠ 0)]
  rw [Nat.card_eq_fintype_card, show Fintype.card {x : ZMod 7 // x ^ 3 = 2} = 0 by decide]
  norm_num
