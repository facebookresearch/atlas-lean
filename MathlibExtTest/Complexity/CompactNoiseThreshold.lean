/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CompactNoiseThreshold
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open scoped ContDiff in
example (b : ℝ → ℝ) (hs : ContDiff ℝ ∞ b) (hp : ∀ x, 0 ≤ b x)
    (h : ∀ x, 1 ≤ |x| → b x = 0) (unit : (∫ y in (-1:ℝ)..1, b y) = 1) :=
  (compact_noise_threshold b hs hp h unit).2 2
