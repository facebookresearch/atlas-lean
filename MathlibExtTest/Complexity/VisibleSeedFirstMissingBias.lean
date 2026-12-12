/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.VisibleSeedFirstMissingBias
public meta import MathlibExt.Complexity.VisibleSeedFirstMissingBias

open VisibleBias
#guard cover 0 [1,2,3,9,10] == 6
#guard cover 0 [1,1,3,6] == 11
#guard cover 0 [2,2] == 0
private def obs (i : Fin 4) := decide (i.val=0)
example : ¬∃ D : Finset Bool,(Finset.univ.filter (fun i => obs i ∈ D)).card=2 := by
  have mem (j : Bool) : j ∈ [true,false] ↔ ∃ x,obs x=j := by
    cases j
    · exact ⟨fun _ => ⟨1,rfl⟩,by simp⟩
    · exact ⟨fun _ => ⟨0,rfl⟩,by simp⟩
  exact (resolution obs [true,false] (by decide) mem (by decide)).2.1
