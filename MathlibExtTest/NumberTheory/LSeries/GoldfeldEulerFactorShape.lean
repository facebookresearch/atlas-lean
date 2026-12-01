/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.LSeries.GoldfeldEulerFactorShape

/-!
# Tests for the shape of the Euler factors in Goldfeld's condition (C2)
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.LSeries.GoldfeldEulerFactorShape

/-- At an inert prime (`χ_p = -1`) the factor `(1 + aX + pX²)/(1 + aX + pX²)` has the (C2) shape. -/
example (a : ℝ) (ha : |a| ≤ 2 * Real.sqrt 5) : ∃ α β α' β' : ℂ,
    ‖α‖ ≤ Real.sqrt (5 : ℕ) ∧ ‖β‖ ≤ Real.sqrt (5 : ℕ) ∧ ‖α'‖ ≤ Real.sqrt (5 : ℕ) ∧
      ‖β'‖ ≤ Real.sqrt (5 : ℕ) ∧
      ∀ X : ℂ, (1 + a * X + ((5 : ℕ) : ℂ) * X ^ 2) * ((1 + α' * X) * (1 + β' * X)) =
        ((1 + α * X) * (1 + β * X)) * (1 - ((-1 : ℝ) : ℂ) * a * X +
          ((-1 : ℝ) : ℂ) ^ 2 * ((5 : ℕ) : ℂ) * X ^ 2) :=
  (MetaMathlibExt.goldfeld_eulerFactor_shape 5 Nat.prime_five (-1) (by norm_num)).1 a
    (by exact_mod_cast ha)

/-- The linear case with `χ_p = 0` and `a = 1`: `(1 + X)/1` has the (C2) shape, for instance with
`α = 1` and `β = α' = β' = 0`, since `(1 + X) · 1 · 1 = (1 + X) · 1 · (1 - 0)` and `1 ≤ √5`. -/
example : ∃ α β α' β' : ℂ,
    ‖α‖ ≤ Real.sqrt (5 : ℕ) ∧ ‖β‖ ≤ Real.sqrt (5 : ℕ) ∧ ‖α'‖ ≤ Real.sqrt (5 : ℕ) ∧
      ‖β'‖ ≤ Real.sqrt (5 : ℕ) ∧
      ∀ X : ℂ, (1 + ((1 : ℝ) : ℂ) * X) * ((1 + α' * X) * (1 + β' * X)) =
        ((1 + α * X) * (1 + β * X)) * (1 - ((0 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * X) :=
  (MetaMathlibExt.goldfeld_eulerFactor_shape 5 Nat.prime_five 0 (by norm_num)).2 1 (by norm_num)

end MathlibExtTest.NumberTheory.LSeries.GoldfeldEulerFactorShape
