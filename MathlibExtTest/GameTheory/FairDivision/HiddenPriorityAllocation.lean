/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.HiddenPriorityAllocation
import Mathlib.Tactic

open MathlibExt.GameTheory.HiddenPriorityAllocation

example : queue {1} 2=[0, 1, 3, 2] := by decide
