/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Complexity.IndependentOutcomeSeedDenominator
public meta import MathlibExt.Complexity.IndependentOutcomeSeedDenominator

open ProductSeed
#guard population [(1,1),(1,1),(1,2)] == 12
#guard tickets [(1,1),(1,2)] (true,true,()) == 2
#guard population [] == 1
private def joint := [(1,1),(1,1)]
example : let _ := Classical.decEq (Outcome joint)
          ¬∃ f : Fin 2 → Outcome joint,∀ x,population joint*
    (Finset.univ.filter (fun i => f i=x)).card=2*tickets joint x := by
  intro _ f; have h := ((exactSize joint (by simp [joint]) 2).2.1).1 ⟨by decide,f⟩
  exact (by decide : ¬population joint ∣ 2) h.2
example : population [(1,0),(0,1),(1,2)]=3 := by decide
