/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductTestInteractions
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {A : Type} [Fintype A] [Nonempty A] [DecidableEq A] (p : A → ℝ)
    (hp : ∀ a, 0 < p a) (mass : ∑ a, p a = 1) := product_test_interactions 3 p hp mass
