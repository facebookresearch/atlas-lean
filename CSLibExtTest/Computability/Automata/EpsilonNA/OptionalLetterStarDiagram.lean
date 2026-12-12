/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.EpsilonNA.OptionalLetterStarDiagram

/-! # The long-branch silent link is required even when the consumed word is unchanged -/

namespace CSLibExtTest.OptionalLetterStarDiagram

open OptionalLetterStar

-- For the word ab, even the complete sequence of optional labels is forced; omitting the
-- silent link between the letters cannot give a second accepting trace.
example (cs : List (Option Bool)) (hw : cs.reduceOption = [false,true]) :
    (∃ t ∈ diagram.accept, diagram.IsPath 0 t cs) ↔
      cs = [none,none,some false,none,some true] := by
  rw [traces_iff]
  constructor
  · rintro ⟨ts,rfl,he⟩
    have henc : encode ts = encode [true] := he.symm.trans hw
    obtain rfl := encode_injective henc
    rfl
  · rintro rfl; exact ⟨[true],rfl,rfl⟩

-- A short block followed by a long one must be distinguished from the opposite ordering.
example : [false,false,true] ∈ diagram.accepts ∧
    encode [false,true] ≠ encode [true,false] := by
  constructor
  · exact ((diagram_correct.2 _).mpr ⟨[false,true],rfl,fun _ he => encode_injective he⟩)
  · decide

-- A leading b and a second b after a long block both fail; the empty input succeeds.
example : [] ∈ diagram.accepts ∧ [true] ∉ diagram.accepts ∧ [false,true,true] ∉ diagram.accepts := by
  rw [diagram_correct.1]
  simp only [← RegularExpression.rmatch_iff_matches']
  decide

end CSLibExtTest.OptionalLetterStarDiagram
