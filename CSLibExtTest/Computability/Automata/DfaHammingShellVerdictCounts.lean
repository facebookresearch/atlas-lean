/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.DfaHammingShellVerdictCounts
public meta import CSLibExt.Computability.Automata.DfaHammingShellVerdictCounts

open ShellVerdict
private def last : DFA Bool Bool := ⟨fun _ b => b,false,{true}⟩
private instance : DecidablePred (· ∈ last.accept) := fun q => inferInstanceAs (Decidable (q=true))
#guard tally last [false,false,false] 2 false == 2
#guard (sphere [true,false] 3).isEmpty
