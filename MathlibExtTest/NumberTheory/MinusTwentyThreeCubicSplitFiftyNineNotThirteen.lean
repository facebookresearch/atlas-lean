/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MinusTwentyThreeCubicSplitFiftyNineNotThirteen

open MetaMathlibExt NumberField
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (h : θ ^ 2 = -23) : ¬ ∃ x : 𝓞 K, Algebra.norm ℤ x = 13 := by
  rintro ⟨x,hx⟩
  exact (minus_twenty_three_cubic_split_fifty_nine_not_thirteen hK θ h).2.2.1 x hx
