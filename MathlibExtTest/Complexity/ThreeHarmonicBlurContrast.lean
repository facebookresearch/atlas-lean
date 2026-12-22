/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeHarmonicBlurContrast
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Compute the pair's harmonic signal before blurring. A uniform background has
-- zero harmonics at these frequencies, while the two opposite offsets average.
open Real in
example (a z g : ℝ) :
    let read := fun (j : ℕ) => g*z^(j^2)*(cos (j*a)+cos (j*(-a)))/2
    read 1=g*z*cos a ∧ read 2=g*z^4*(2*(cos a)^2-1) ∧
      read 3=g*z^9*cos a*(4*(cos a)^2-3) := by
  intro read; dsimp only [read]; push_cast; norm_num [mul_neg,cos_neg,cos_two_mul,cos_three_mul]
  exact ⟨by ring,by ring,by ring⟩
