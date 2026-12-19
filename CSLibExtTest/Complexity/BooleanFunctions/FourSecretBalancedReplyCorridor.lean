/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.FourSecretBalancedReplyCorridor
public meta import CSLibExt.Complexity.BooleanFunctions.FourSecretBalancedReplyCorridor

import Mathlib.Tactic
open FourReply
example : ¬common 1 1 0 1 1 1 1 := by
  intro h; have bad := (corridor 1 1 0 (by decide) 1 1 1 1).1 h; revert bad; decide
example : common 1 1 1 2 2 2 2 := by refine ⟨0,0,0,?_⟩; decide
-- Individual budgets can permit a transcript even though the equal budget of one cannot.
example : common 1 1 0 0 1 1 2 := (corridor 1 1 0 (by decide) 0 1 1 2).2 (by decide)
