/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.ShoupMultiplication
import Mathlib.Tactic.NormNum

/-!
# Tests for Shoup's modular multiplication with a precomputed quotient

`quotient_estimate` is applied to a fixed modulus `p` and factor `W` with their precomputed word
`W'`, for every input word `T`, reduced modulo `p` or not: once in a toy word base `β = 16`, and
once in the word base `β = 2⁶⁴` with the modulus `p = 2⁶³ - 25`, close to the largest modulus that
`2 * p < β` allows.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.ShoupMultiplication

/-- With `β = 16`, `p = 7`, so that `2 * p < β`, and `W = 6`, the precomputed word is
`W' = ⌊6 * 16 / 7⌋ = 13`. For every input `T < 16`, the remainder candidate `r` is the difference
of the low words modulo `16`, and one conditional subtraction gives `6 * T % 7`. For `T = 11`,
`Q = 8` and `r = 66 - 56 = 10`: the low words `2` and `8` of `66` and `56` wrap around,
`(2 - 8) % 16 = 10`, and the subtraction is taken, `10 - 7 = 3 = 66 % 7`. -/
example (T : ℕ) (hT : T < 16) :
    let Q : ℕ := 13 * T / 16
    let r : ℤ := 6 * T - Q * 7
    r = (6 * T % 16 - Q * 7 % 16) % 16 ∧ (if 7 ≤ r then r - 7 else r) = 6 * T % 7 := by
  intro Q r
  obtain ⟨-, -, -, -, -, -, -, -, hlow, hsub⟩ :=
    quotient_estimate (β := 16) (p := 7) (W := 6) (W' := 13) (Q := Q) (r := r) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hT rfl rfl
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hsub⟩

/-- With the word base `β = 2⁶⁴`, the modulus `p = 2⁶³ - 25 = 9223372036854775783`, so that
`2 * p < β`, and the factor `W = 5375270654777870841`, the precomputed word is
`W' = ⌊W * 2⁶⁴ / p⌋ = 10750541309555741711`. For every 64-bit input `T`, the remainder candidate
is the difference of the low words modulo `2⁶⁴`, and one conditional subtraction gives
`W * T % p`. -/
example (T : ℕ) (hT : T < 2 ^ 64) :
    let Q : ℕ := 10750541309555741711 * T / 2 ^ 64
    let r : ℤ := 5375270654777870841 * T - Q * 9223372036854775783
    r = (5375270654777870841 * T % 2 ^ 64 - Q * 9223372036854775783 % 2 ^ 64) % 2 ^ 64 ∧
      (if 9223372036854775783 ≤ r then r - 9223372036854775783 else r) =
        5375270654777870841 * T % 9223372036854775783 := by
  intro Q r
  obtain ⟨-, -, -, -, -, -, -, -, hlow, hsub⟩ :=
    quotient_estimate (β := 2 ^ 64) (p := 9223372036854775783) (W := 5375270654777870841)
      (W' := 10750541309555741711) (Q := Q) (r := r) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hT rfl rfl
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hsub⟩

end Cslib.Algorithms.Lean.ShoupMultiplication
