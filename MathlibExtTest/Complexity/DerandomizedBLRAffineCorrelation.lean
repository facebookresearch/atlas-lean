/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DerandomizedBLRAffineCorrelation

open BooleanCube Finset
open scoped BigOperators

-- With unbiased sampling and perfect acceptance the resulting correlation magnitude is one.
example {n : ℕ} (f φ : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (nn : ∀ x, 0 ≤ φ x) (hn : (𝔼 x, φ x) = 1)
    (hb : ∀ S ≠ ∅, |boolFourierCoeff n φ S| ≤ 0)
    (ha : (𝔼 y, φ y * 𝔼 x, if f y * f x = f (cubeMul y x) then (1 : ℝ) else 0) = 1) :
    ∃ S, 1 ≤ |boolFourierCoeff n f S| := by
  simpa using derandomized_blr_affine_correlation f φ hf nn hn (le_refl 0) hb
    (θ := 1) (by simpa using ha)
