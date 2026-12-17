/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RevealedVariancePerSymbol
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (p : Bool → ℝ) (hn : ∀ b, 0 ≤ p b) (hp : (∑ b, p b) = 1) :=
  revealed_variance_per_symbol p hn hp 3
