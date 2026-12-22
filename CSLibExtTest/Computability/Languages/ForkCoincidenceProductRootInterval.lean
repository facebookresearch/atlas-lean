/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ForkCoincidenceProductRootInterval
public meta import CSLibExt.Computability.Languages.ForkCoincidenceProductRootInterval

import Mathlib.Tactic
open ForkMass
-- Product four is compatible with totals four and five, but not three.
example : feasible (.fork 4 (.tip 1 4) (.tip 1 4)) 5 := by
  refine ⟨by norm_num,1,4,?_,?_,?_,?_⟩ <;> norm_num [feasible]
-- The lower endpoint occurs strictly inside the allowed split, at two times two.
example : band (.fork 4 (.tip 1 4) (.tip 1 4))=some (4,5) := by norm_num [band]
example : band (.fork 1 (.tip 2 3) (.tip 2 3))=none := by norm_num [band]
