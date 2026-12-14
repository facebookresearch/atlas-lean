/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.UniformReadyTaskDiamondTest
public meta import CSLibExt.Algorithms.Lean.Probability.UniformReadyTaskDiamondTest

open ReadyOrder
private def req (i : Fin 3) : Finset (Fin 3) := if i=2 then {0} else ∅
#guard bill req {0,1,2} [0,1,2] == some 4
#guard bill req {0,1,2} [1,0,2] == some 2
#guard bill req {0,1,2} [2,0,1] == none

example : ¬(∃ d,0 < d ∧ ∀ w n,bill req {0,1,2} w=some n → n=d) := by
  rintro ⟨d,_,all'⟩
  have l := all' [0,1,2] 4 (by decide); have r := all' [1,0,2] 2 (by decide)
  exact (by decide : (4:Nat)≠2) (l.trans r.symm)
