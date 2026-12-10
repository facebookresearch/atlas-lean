/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.RelativelyFreeGroups

open MathlibExt.GroupTheory.HallVerbalFinitenessRelativelyFreeKourovka12Problem31Wanted

-- A free group is relatively free on its generators.
example (α : Type) : IsRelativelyFree (FreeGroup α) :=
  ⟨α, FreeGroup.of, FreeGroup.closure_range_of α,
    fun y => ⟨FreeGroup.lift y, fun _ => FreeGroup.lift_apply_of⟩⟩
