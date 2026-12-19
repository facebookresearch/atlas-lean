/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.ClocklessMemoryOfTypeFairPrefixExtractors
public meta import CSLibExt.Algorithms.Lean.Probability.ClocklessMemoryOfTypeFairPrefixExtractors

import Mathlib.Tactic
open ExtractorClock

example : (stock 2,stock 3,stock 4) = (2,4,2) := by decide
example : (bank 3 1).count none = 1 ∧ (bank 4 1).count none = 0 := by decide
