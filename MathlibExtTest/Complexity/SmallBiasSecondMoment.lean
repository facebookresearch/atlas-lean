/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmallBiasSecondMoment

open BooleanCube Finset
open scoped BigOperators

open scoped NNReal

-- Exact parity balance preserves every second moment, not just means of sign-valued functions.
example {n : ℕ} (φ : BoolCube n → ℝ≥0) (f : BoolCube n → ℝ) (hn : (𝔼 x, (φ x : ℝ)) = 1)
    (hb : ∀ S : Finset (Fin n), S ≠ ∅ → |boolFourierCoeff n (fun x => (φ x : ℝ)) S| ≤ 0) :
    (𝔼 x, (φ x : ℝ) * f x ^ 2) = 𝔼 x, f x ^ 2 := by
  apply sub_eq_zero.mp
  simpa using smallBias_second_moment_error φ f (le_refl 0) hn hb
