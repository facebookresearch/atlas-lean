/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.RotationComparisonPanelFairness
public meta import CSLibExt.Complexity.BooleanFunctions.RotationComparisonPanelFairness

import Mathlib.Tactic
open CutFair Finset
-- As the cut moves from zero to two, exactly the straddling comparisons change.
example : (¬((0:ZMod 5).val < (3:ZMod 5).val ↔ ((0:ZMod 5)-2).val < ((3:ZMod 5)-2).val)) := by
  apply (crossed 5 0 3 2).2; decide
