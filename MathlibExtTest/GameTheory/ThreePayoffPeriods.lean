/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ThreePayoffPeriods
import Mathlib.Tactic

open MathlibExt.GameTheory.ThreePayoffPeriods

example : ¬∃ w, Realizes 3 0 0 3 1 1 2 w := by
  rw [(period 3 0 0 3 1 1 2 (by decide) (by decide)).1]; decide
