/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinomialBlurCumulants
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (N : ℕ) (a b : ℝ) (pN : 0<N) :
    (N:ℝ)*(a-b)=1 → -(N:ℝ)*(a^2-b^2)= -1 → 2*(N:ℝ)*(a^3-b^3)=13/8 →
      N=2 ∧ a=3/4 ∧ b=1/4 := by
  intro one two three
  have h := (binomial_blur_cumulants 2 (by decide) (3/4) (1/4) (by norm_num)).2.2.1 N a b pN
  apply h.mp; apply Prod.ext
  · dsimp; linear_combination one
  · apply Prod.ext
    · dsimp; linear_combination two
    · dsimp; linear_combination three
