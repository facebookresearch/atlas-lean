/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.GaudronRemondDegreeBound

open Real

-- The bound with the constants `c₁(b)` and `c₂(b)`.
example (b : ℕ) (hb : 1 ≤ b) {D M x : ℝ} (hD : 1 ≤ D) (hM : 1 ≤ M) (hx : 0 < x)
    (h : x ≤ 50 * exp 12.5 * (4 * b : ℝ) ^ (64 * b ^ 2 + 12) * (b : ℝ) ^ 6 * D * M *
      (2568 * M + 16 * log x)) :
    x ≤ GaudronRemond.c₁ b * GaudronRemond.c₂ b * D * M * max M (log D) :=
  GaudronRemond.le_c₁_mul_c₂_mul_of_le_mul_add_log b hb hD hM hx h

-- The bound with `(8b)^(64 b²)`, for `b = 1` and `D = M = 1`.
example {x : ℝ} (hx : 0 < x)
    (h : x ≤ 50 * exp 12.5 * (4 * (1 : ℕ) : ℝ) ^ (64 * 1 ^ 2 + 12) * ((1 : ℕ) : ℝ) ^ 6 * 1 * 1 *
      (2568 * 1 + 16 * log x)) :
    x ≤ (8 * (1 : ℕ) : ℝ) ^ (64 * 1 ^ 2) * 1 * 1 * max 1 (log 1) :=
  GaudronRemond.le_of_le_mul_add_log 1 le_rfl le_rfl le_rfl hx h
