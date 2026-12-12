/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LutzNagellDiscriminant
import Mathlib.Tactic.NormNum

/-!
# Tests for the discriminant step of the Lutz–Nagell theorem
-/

namespace MathlibExtTest.LutzNagellDiscriminant

open WeierstrassCurve

/-- The curve $y^2 = x^3 - 25x$. -/
abbrev E₅ : WeierstrassCurve ℚ := ⟨0, 0, 0, -25, 0⟩

/-- On $y^2 = x^3 - 25x$, doubling $P = (-4, 6)$ gives a point whose $x$-coordinate is not an
integer, since $6^2 = 36$ does not divide $4 \cdot (-25)^3 = -62500$. -/
example (h : E₅.toAffine.Nonsingular ((-4 : ℤ) : ℚ) ((6 : ℤ) : ℚ)) {x' y' : ℚ}
    (h' : E₅.toAffine.Nonsingular x' y')
    (h2P : 2 • Affine.Point.some _ _ h = Affine.Point.some x' y' h') :
    ¬ ∃ m : ℤ, x' = m := fun hm ↦ by
  have := sq_dvd_of_two_nsmul_integral E₅ (a := -25) (b := 0) rfl rfl rfl (by norm_num)
    (by norm_num) h (by norm_num) h' h2P hm
  omega

/-- Milne's form, with its binders: on $y^2 = x^3 + 1$ (where $4a^3 + 27b^2 = 27$), a point with
integer coordinates whose double has integer coordinates has $y = 0$ or $y \mid 27$. -/
example {x y : ℤ} (h : (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular x y)
    (h2P : ∀ (x' y' : ℚ) (h' : (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular x' y'),
      2 • Affine.Point.some (x : ℚ) (y : ℚ) h = Affine.Point.some x' y' h' →
        ∃ m n : ℤ, x' = m ∧ y' = n) :
    y = 0 ∨ y ∣ 27 := by
  simpa using eq_zero_or_dvd_of_two_nsmul_integral _ (a := 0) (b := 1) rfl rfl rfl
    (by norm_num) (by norm_num) h h2P

end MathlibExtTest.LutzNagellDiscriminant
