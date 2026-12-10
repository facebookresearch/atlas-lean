/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ExtraTribFiniteInversion
import MathlibExt.NumberTheory.TribonacciInt

/-! # Tests for finite difference-inversion of extraTribs -/

namespace MetaMathlibExt

-- At indices -1 through 2 the values are 0, 0, 1, 1. The third forward
-- difference at -1 is -2, so one factor of two is forced, but not two.
example :
    let d : ℤ → ℤ := fun n => tribonacciInt (n + 1) - tribonacciInt n
    let x := (d 1 - d 0) - (d 0 - d (-1))
    x = -2 ∧ (2 : ℤ) ∣ x ∧ ¬ (4 : ℤ) ∣ x := by
  change
    let x := ((tribonacciInt 2 - tribonacciInt 1) - (tribonacciInt 1 - tribonacciInt 0)) -
      ((tribonacciInt 1 - tribonacciInt 0) - (tribonacciInt 0 - tribonacciInt (-1)))
    x = -2 ∧ (2 : ℤ) ∣ x ∧ ¬ (4 : ℤ) ∣ x
  simp only [tribonacciInt_neg_one, tribonacciInt_zero, tribonacciInt_one, tribonacciInt_two]
  decide

example (hS : IsExtraTrib tribonacciInt) (f : ℕ → ℤ → ℤ) (h₀ : f 0 = tribonacciInt)
    (htrib : ∀ k, IsExtraTrib (f (k + 1))) :
    ¬ (∀ k n, f (k + 1) (n + 1) - f (k + 1) n = f k n) :=
  fun hdiff => extraTrib_not_infinitely_invertible tribonacciInt hS
    ⟨f, h₀, fun k => ⟨htrib k, hdiff k⟩⟩

end MetaMathlibExt
