/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.Language
public import CSLibExt.Computability.Automata.BlindAlternatingFiniteAutomata

@[expose] public section

namespace Cslib.BlindAlternatingFiniteAutomataWanted

/-- **Emptiness of a BAFA.** The language of the automaton is empty: no input is
accepted with any certificate. -/
def IsEmpty {n k l : ℕ} (B : BAFA n k l) : Prop :=
  language B = 0

end Cslib.BlindAlternatingFiniteAutomataWanted
