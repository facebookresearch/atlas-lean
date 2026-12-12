/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DfaFinalSetLengthCensusTest
public meta import CSLibExt.Computability.Automata.DfaFinalSetLengthCensusTest

open LengthFinal
private def lastBit : DFA Bool Bool := ⟨fun _ a => a,false,∅⟩
#guard signature lastBit 0 true == 0
#guard signature lastBit 3 true == 4
#guard signature lastBit 3 false == 4
