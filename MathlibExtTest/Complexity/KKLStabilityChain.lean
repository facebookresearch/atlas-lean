/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.KKLStabilityChain
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 5 → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1) (zero : (𝔼 x, f x) = 0) :=
  (kkl_stability_chain f sg zero).1
