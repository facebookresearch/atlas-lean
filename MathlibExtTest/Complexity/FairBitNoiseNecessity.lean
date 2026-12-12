/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FairBitNoiseNecessity
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (r : ℝ) (hr : 0 ≤ r) (all : ∀ a b : ℝ,
    ((|a+r*b|^(5:ℝ) + |a-r*b|^(5:ℝ))/2)^(1/(5:ℝ)) ≤
    ((|a+b|^(2:ℝ) + |a-b|^(2:ℝ))/2)^(1/(2:ℝ))) :=
  (fair_bit_noise_necessity 2 5 r (by norm_num) (by norm_num) hr all).1
