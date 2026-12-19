/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.PairedEquality
public meta import CSLibExt.Logics.Propositional.CNF.PairedEquality

open Cslib.Logic.LegacyPL.PairedEquality

private def bits (n : Nat) : Bool := n == 1
private def bad (r : List (Nat × Nat)) :=
  ((compile r).filter fun c => !(c.any fun p => bits p.1 == p.2)).length

#guard (compile [(2,5)]).length == 2
#guard (compile [(2,5)]).head? == some [(2,false),(5,true)]
#guard bad [] == 0
#guard bad [(1,1),(3,4)] == 0
#guard bad [(1,2),(1,2),(0,1),(3,4)] == 3
example (ps : List (Nat × Nat)) : (compile ps).length = 2*ps.length :=
  (specification bits ps).2.1
