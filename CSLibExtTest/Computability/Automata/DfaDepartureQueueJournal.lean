/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.DfaDepartureQueueJournal
public meta import CSLibExt.Computability.Automata.DfaDepartureQueueJournal

open DepartureLog
private def m : DFA Bool Bool := ⟨fun _ a => a,false,Set.univ⟩
private def J := journal m false [true,true,false,false]
#guard J true == [true,false]
#guard (replay m 4 false J).map Prod.fst == some [true,true,false,false]
#guard (replay m 5 false J).isNone
