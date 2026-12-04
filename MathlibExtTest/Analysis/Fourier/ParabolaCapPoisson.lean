/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.ParabolaCapPoisson

/-!
# Lattice sums of a parabolic cap: API checks
-/

@[expose] public section

open MetaMathlibExt

/-- For `R = 1` and `β = 0` the sum is `(1 - 0)_+ = 1` (the terms `m = ±1` vanish), and the bound is
`4/3 + 1/3 + ζ(3)/π³`. -/
example : ∑' m : ℤ, max (1 - ((m : ℝ) + 0) ^ 2) 0 ≤
    4 / 3 * √1 ^ 3 + √1 / 3 + (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / Real.pi ^ 3 :=
  tsum_max_sub_sq_le zero_le_one 0

#check @tsum_max_sub_sq_le
