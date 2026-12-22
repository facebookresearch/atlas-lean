/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.SingleFlipDfaVerdictProfile
public meta import CSLibExt.Computability.Automata.SingleFlipDfaVerdictProfile

open FlipProfile
private def last : DFA Bool Bool := ⟨fun _ b => b,false,{true}⟩
private instance instDecidableLastAccept : DecidablePred (· ∈ last.accept) :=
  fun b => inferInstanceAs (Decidable (b=true))
#guard scan last false [true,false,true] (suffixes last [true,false,true]).2 == [true,true,false]
#guard scan last false [] [] == []
