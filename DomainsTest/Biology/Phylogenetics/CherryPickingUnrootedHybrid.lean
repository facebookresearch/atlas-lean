/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.CherryPickingUnrootedHybrid

/-! # Boundary cases for unrooted forest cherry picking -/

@[expose] public section

open MathlibExt.Biology.Phylogenetics.TreeCount Phylogenetics.CherryPicking

private def edge : Drawing Bool := {.node (.leaf true) (.leaf false)}
private def isolates : Drawing Bool := {.leaf false, .leaf true}

example : Picking {false} {.leaf false} {.leaf false} [] false := .last false

example : IsCherry edge true false := by
  refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [], _, rfl, .inl ?_⟩
  all_goals decide

example : ∃ xs z, Picking {true, false} edge isolates xs z := by
  apply exists_picking <;> decide

end
