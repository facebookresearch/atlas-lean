/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmoothScoreReplacement
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (X : Fin 2 → Bool → ℝ) (Y : Fin 2 → Fin 3 → ℝ)
    (m : ∀ i, (𝔼 a, X i a) = 𝔼 b, Y i b) (v : ∀ i, (𝔼 a, X i a ^ 2) = 𝔼 b, Y i b ^ 2)
    (φ : ℝ → ℝ) (h : ContDiff ℝ 3 φ) (zero : ∀ x, |iteratedDeriv 3 φ x| ≤ 0) :
    (𝔼 a : Fin 2 → Bool, φ (∑ i, X i (a i))) = 𝔼 b : Fin 2 → Fin 3, φ (∑ i, Y i (b i)) := by
  apply sub_eq_zero.mp
  simpa using smooth_score_replacement 2 X Y m v φ h 0 zero
