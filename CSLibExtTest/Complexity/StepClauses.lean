/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.StepClauses
meta import CSLibExt.Complexity.StepClauses

/-! # Reject mixed successor instructions, bad head fields and nonlocal tape changes -/
open Cslib.Complexity.StepClauses Cslib.Logic.LegacyPL
private def M : Table 2 := fun q a b => if q = 0 && !a then
    if b then some (1,true,some true) else some (0,false,some false)
  else none
private def c (q : Fin 2) (h : Fin 3) (bits : Vector Bool 3) : Cfg 2 3 := (q,h,fun i => bits[i])
private def src := c 0 1 #v[true,false,false]
private def yes := c 1 2 #v[true,true,false]
private def ok (v : ℕ → Bool) := (compile M 3).all fun clause => clause.any fun (i,b) => v i == b
#guard ok (pairBits src yes)
#guard ok (pairBits src (c 0 0 #v[true,false,false]))
#guard !(ok (pairBits src (c 0 2 #v[true,true,false])))
#guard !(ok (pairBits src (c 1 0 #v[true,true,false])))
#guard !(ok (pairBits src (c 1 2 #v[false,true,false])))
#guard !(ok (pairBits yes yes))
#guard ok (pairBits (c 0 0 #v[false,true,false]) (c 0 0 #v[false,true,false]))
-- Old control occupies 0,1; the new block starts at 9. Destroy the old one-hot or a sentinel.
#guard !(ok (Function.update (pairBits src yes) 1 true))
#guard !(ok (Function.update (pairBits src yes) 2 false))
#guard !(ok (Function.update (pairBits src yes) 5 true))
#guard !(ok (Function.update (pairBits src yes) 9 true))
-- Proof interface only: an edge from the enabled entry `M 0 false true`, then the formula.
example : Edge M src yes := by
  rw [edge_iff_branch]
  refine ⟨true,1,true,some true,by decide,rfl,by decide,?_⟩
  funext i; revert i; decide
example : (compile M 3).Satisfies (pairBits src yes) := by
  rw [encoded_iff,edge_iff_branch]
  refine ⟨true,1,true,some true,by decide,rfl,by decide,?_⟩
  funext i; revert i; decide
example (d : Cfg 2 3) (h : Reads (pairBits src yes) true d) : d = yes :=
  ((reads_pairBits_iff src yes src d).2).1 h
