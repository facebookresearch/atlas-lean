/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RedrawResidualMoments
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (w : Bool → ℝ) (p : ∀ a, 0 ≤ w a) (s : (∑ a, w a) = 1) (f : Bool → Bool → ℝ)
    (h : ∀ x a, f x a = -1 ∨ f x a = 1) :=
  redraw_residual_moments ⟨w,s⟩ w p p s f h (3 / 2) (by norm_num)
