/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Nat.CeilSqrt

/-! # Boundary checks for the ceiling square root -/

@[expose] public section

namespace MathlibExt.Data.Nat.CeilSqrt

/-- Zero and one are fixed points. -/
theorem endpoints : (ceilSqrt 0, ceilSqrt 1) = (0, 1) := by decide

/-- Crossing a square changes the root just after the square, not at the square. -/
theorem around_sixteen : (ceilSqrt 15, ceilSqrt 16, ceilSqrt 17) = (4, 4, 5) := by decide +kernel

/-- On every perfect square, the coverage and minimality bounds meet. -/
theorem perfect_square (k : ℕ) : ceilSqrt (k ^ 2) = k := by
  apply Nat.le_antisymm (ceilSqrt_le_iff.mpr le_rfl)
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (le_ceilSqrt_sq _)

end MathlibExt.Data.Nat.CeilSqrt
