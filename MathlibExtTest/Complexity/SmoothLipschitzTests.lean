/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmoothLipschitzTests
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open scoped ContDiff NNReal in
example (f : ℝ → ℝ) (h : LipschitzWith 1 f) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    ∀ x, |g x - f x| ≤ 1 / 4 := by
  obtain ⟨_,C⟩ := smooth_lipschitz_tests
  obtain ⟨g,s,b,_⟩ := C 1 f h (1/4) (by norm_num)
  exact ⟨g,s,by simpa using b⟩
