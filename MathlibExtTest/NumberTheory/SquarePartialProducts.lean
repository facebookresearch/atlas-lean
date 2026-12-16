/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarePartialProducts

/-! # Square prefixes of an increasing sequence -/

open MathlibExt.NumberTheory.SquarePartialProductsErdosProblem437Wanted

-- Do not count the empty product as a square prefix.
example (a : ℕ → ℕ) : squarePartialProductCount a 0 = 0 := by simp [squarePartialProductCount]

-- The partial products of 2, 8, 9 are 2, 16, 144.
example : squarePartialProductCount (fun i => [2, 8, 9][i]!) 3 = 2 := by decide +kernel

example : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop, ∃ k : ℕ, ∃ a : ℕ → ℕ,
    StrictMonoOn a (Set.Iio k) ∧ (∀ i < k, 1 ≤ a i ∧ a i ≤ x) ∧
      (x : ℝ) ^ (1 - ε) < squarePartialProductCount a k := manySquarePartialProducts_holds
