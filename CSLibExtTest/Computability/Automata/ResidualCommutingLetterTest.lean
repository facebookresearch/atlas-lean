/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.ResidualCommutingLetterTest
public meta import CSLibExt.Computability.Automata.ResidualCommutingLetterTest

open LetterDiamonds
private def last : DFA Bool Bool := ⟨fun _ b => b,false,{true}⟩
example : ¬Cslib.Language.StateEquivalent last (last.eval [true,false])
    (last.eval [false,true]) := by
  intro h; have eq := Set.ext_iff.mp h []; change (false=true ↔ true=true) at eq; simp at eq
