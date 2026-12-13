/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.StablePassSubwordProjectionAudits
public meta import MathlibExt.Combinatorics.Words.StablePassSubwordProjectionAudits

import Mathlib.Tactic
open PassAudit
private def z (i : Fin 4) : Nat := if i=0 ∨ i=2 then 1 else 0
#guard key z 3 < key z 0 && key z 0 < key z 2
private def target (j : Nat) : Fin 4 := if j=0 then 3 else if j=1 then 0 else 2
example (stage : Fin 4 → Nat) (h : ∀ j<2,key stage (target j)<key stage (target (j+1))) :
    1≤stage 2 := by
  have e:=(passes (m:=2) target (by intro j hj; interval_cases j <;> decide)).2 stage h
  exact e
