/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RankCutVariationBounds
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (tot : (∑ i, p i) = 1)
    (T : Finset I) (nt : T.Nonempty) (nc : Tᶜ.Nonempty)
    (top : ∀ i ∈ T, ∀ j ∉ T, p j ≤ p i) (x : I) (nonu : p x ≠ 1 / Fintype.card I) :
    (∑ i ∈ T, (p i - 1 / Fintype.card I)) ≠ 0 := by
  intro z
  exact nonu ((rank_cut_variation_bounds p tot T nt nc top).2.2.mp z x)
