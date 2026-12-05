/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.NumberTheory.BarrettReduction

/-!
# Barrett reduction tests

`quotient_estimate` at the worked example of the source, where the estimate is exact, and at an
input where it is two too small; and an input with radix `b = 2` at which the residue identity
fails, so the radix bound is not idle.
-/

namespace Cslib.Algorithms.Lean.BarrettReductionTests

open Cslib.Algorithms.Lean.BarrettReduction

/-! ## The source's worked example

HAC Example 14.46: `b = 4`, `k = 3`, `x = (313221)₄ = 3561` and `m = (233)₄ = 47`, with
`μ = 87`, `q₁ = (3132)₄ = 222`, `q₃ = (1023)₄ = 75`, `r₁ = (3221)₄ = 233`,
`r₂ = (3011)₄ = 197` and `x mod m = r₁ - r₂ = 36`. -/

-- The example's quantities, computed independently.
example : 87 = 4 ^ (2 * 3) / 47 ∧ 222 = 3561 / 4 ^ (3 - 1) ∧ 75 = 222 * 87 / 4 ^ (3 + 1) ∧
    3561 / 47 = 75 ∧ 3561 % 4 ^ (3 + 1) = 233 ∧ 75 * 47 % 4 ^ (3 + 1) = 197 ∧
    3561 % 47 = 233 - 197 := by
  decide

-- Its hypotheses hold, so the estimate applies; here `q₃ = Q`, and no subtraction is needed.
example : 3561 / 47 ≤ 75 + 2 ∧ 75 ≤ 3561 / 47 ∧ 3561 - 75 * 47 < 3 * 47 := by
  obtain ⟨h₁, h₂, -, -, h₃, -⟩ :=
    quotient_estimate (b := 4) (k := 3) (m := 47) (x := 3561) (μ := 87) (q₁ := 222)
      (q₃ := 75) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨h₁, h₂, h₃⟩

example :
    (3561 : Int) - 75 * 47 = ((3561 : Int) % 4 ^ (3 + 1) - 75 * 47 % 4 ^ (3 + 1)) % 4 ^ (3 + 1) :=
  (quotient_estimate (b := 4) (k := 3) (m := 47) (x := 3561) (μ := 87) (q₁ := 222)
    (q₃ := 75) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.2.2.2.2.2.1

/-! ## The estimate can be two too small

At `b = 4`, `k = 3`, `m = 17` and `x = 799 = 47 * 17`: `μ = 240`, `q₁ = 49` and `q₃ = 45`, so
`Q = q₃ + 2`, and both subtractions of `m` are needed. -/

example : 240 = 4 ^ (2 * 3) / 17 ∧ 49 = 799 / 4 ^ (3 - 1) ∧ 45 = 49 * 240 / 4 ^ (3 + 1) ∧
    799 / 17 = 45 + 2 ∧ 799 - 45 * 17 = 2 * 17 ∧ 799 % 17 = 0 := by
  decide

example : ∃ j ≤ 2, j * 17 ≤ 799 - 45 * 17 ∧ 799 - 45 * 17 - j * 17 = 799 % 17 :=
  (quotient_estimate (b := 4) (k := 3) (m := 17) (x := 799) (μ := 240) (q₁ := 49)
    (q₃ := 45) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.2.2.2.2.2.2

/-! ## The radix bound is not idle

At `b = 2`, `k = 6`, `m = 57` and `x = 4061`, every hypothesis but `3 < b` holds: `μ = 71`,
`q₁ = 126` and `q₃ = 69`, so `x - q₃ * m = 128 = b ^ (k + 1)`. Then `3 * m < b ^ (k + 1)` fails,
and the residues modulo `b ^ (k + 1)` give `0` instead of `x - q₃ * m`. -/

example : 2 ^ (6 - 1) ≤ 57 ∧ 57 < 2 ^ 6 ∧ 0 < 4061 ∧ 4061 < 2 ^ (2 * 6) ∧
    71 = 2 ^ (2 * 6) / 57 ∧ 126 = 4061 / 2 ^ (6 - 1) ∧ 69 = 126 * 71 / 2 ^ (6 + 1) ∧
    4061 - 69 * 57 = 2 ^ (6 + 1) ∧ ¬ 3 * 57 < 2 ^ (6 + 1) ∧
    (4061 : Int) - 69 * 57 ≠
      ((4061 : Int) % 2 ^ (6 + 1) - 69 * 57 % 2 ^ (6 + 1)) % 2 ^ (6 + 1) := by
  decide

end Cslib.Algorithms.Lean.BarrettReductionTests
