/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.ReturnErasureNormalPaths
public meta import CSLibExt.Computability.Automata.ReturnErasureNormalPaths

open ReturnErase
#guard follow 0 [(0,1),(1,0),(0,2)] == some 2
#guard follow 0 [(0,1),(0,2)] == none
private def w : List (Nat × Nat) := [(0,1),(1,2),(2,0),(0,2),(2,3)]
private def normal := w.sublists.toFinset.filter (fun v =>
   follow 0 v=some 3 ∧ (0::v.map Prod.snd).Nodup)
#guard normal.card == 2
#guard [(0,1),(1,2),(2,3)] ∈ normal
#guard [(0,2),(2,3)] ∈ normal
