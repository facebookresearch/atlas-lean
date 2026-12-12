/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.EditableDfaTransitionTree
public meta import CSLibExt.Computability.Automata.EditableDfaTransitionTree

open SegmentRun
private def m : DFA Bool Bool := ⟨fun q a => xor q a,false,{true}⟩
private def t := join m (.leaf false) (join m (.leaf true) (.leaf false))
#guard (edit m t 2 true).map (fun (u,n) => (word u,n)) == some ([false,true,true],3)
#guard (edit m t 3 true).isNone
