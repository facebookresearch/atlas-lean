/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Protocol
public import Domains.Games.Go.PureEyeLeaf
public import Domains.Games.Go.TwoEyes

@[expose] public section

namespace Go.Tests

private def p0 : Point 1 3 := (0, 0)
private def p1 : Point 1 3 := (0, 1)
private def p2 : Point 1 3 := (0, 2)
private def line : Board 1 3 := Board.empty.set p0 (some .black) |>.set p1 (some .white)
private def captureState : State 1 3 :=
  { board := line, toMove := .black, history := [{ board := line, toMove := .black }] }

-- Capture happens before suicide/ko checking; the newly empty point is a liberty.
example : (captureState.stoneResult? (Rules.sanko) p2).map (fun x => x.1 p1) = some none := by
  decide
example : (captureState.stoneResult? (Rules.sanko) p2).map (fun x => x.2.black) = some 1 := by
  decide
example : (captureState.play? (Rules.sanko) (.place p2)).isSome = true := by decide

-- Remaining hostile stones are counted, not silently declared dead.
private def enclosed : Board 1 3 := line.set p2 (some .black)
example : margin2 (Rules.sanko) enclosed {} = 2 := by decide
private def blackRegion : Board 1 3 := Board.empty.set p0 (some .black) |>.set p2 (some .black)
example : margin2 (Rules.sanko) blackRegion {} = 6 := by decide
private def mixedRegion : Board 1 3 := Board.empty.set p0 (some .black) |>.set p2 (some .white)
example : margin2 (Rules.sanko) mixedRegion {} = 0 := by decide
example : margin2 (Rules.sanko 1) blackRegion {} = 5 := by decide
example : rawScore (Rules.agaTerritoryStyle) blackRegion {} {p1} .black = 0 := by decide
example : rawScore (Rules.agaAreaStyle) blackRegion {} {p1} .black = 3 := by decide

-- PSK forbids single-point self-capture returning to the empty initial board.
-- Ordinary SSK allows it because the next player differs from the initial one.
private def single : Point 1 1 := (0, 0)
example : ((State.initial : State 1 1).play? (Rules.trompTaylor) (.place single)).isSome = false := by
  decide
example : ((State.initial : State 1 1).play? (Rules.newZealandStyle) (.place single)).isSome = true := by
  decide
example : ((State.initial : State 1 1).play? (Rules.sanko) (.place single)).isSome = false := by
  decide

-- Natural SSK excludes prior stone moves by the mover, not initial/pass states.
example : (State.initial : State 1 1).repetitionForbidden
    (Rules.naturalSituationalArea) Board.empty .white true = False := by decide
example : (State.initial : State 1 1).repetitionForbidden
    (Rules.trompTaylor) Board.empty .white false = True := by decide

-- Empty-board passes are legal under default PSK because passes are exempt.
example : ((State.initial : State 0 3).play? (Rules.sanko) .pass).isSome = true := by decide
example : ((State.initial : State 1 1).play?
    { Rules.sanko with passRepetition := .checked } .pass).isSome = false := by decide

private def afterTwo : Option (State 1 1) := do
  let s ← (State.initial : State 1 1).play? (Rules.sanko) .pass
  s.play? (Rules.sanko) .pass
example : afterTwo.map (·.phase) = some (.finished (.scored 0)) := by decide
private def whiteFirst : State 1 1 := State.initial .white
private def agaAfterTwo : Option (State 1 1) := do
  let s ← whiteFirst.play? (Rules.agaAreaStyle) .pass
  s.play? (Rules.agaAreaStyle) .pass
example : agaAfterTwo.map (·.phase) = some .playing := by decide
example : (agaAfterTwo.bind (fun s => s.play? (Rules.agaAreaStyle) .pass)).map (·.phase) =
    some .agreement := by decide

-- One side cannot unilaterally settle. The opponent accepts the same payload.
private def stopped : State 1 3 := { captureState with board := enclosed, phase := .agreement }
private def proposed := stopped.propose? .black { dead := {p1} }
example : proposed.map (·.phase) = some .agreement := by decide
example : (proposed.bind (fun s => s.accept? (Rules.chineseAgreement) .black)).map (·.phase) =
    some .agreement := by decide
example : (proposed.bind (fun s => s.accept? (Rules.chineseAgreement) .white)).map (·.phase) =
    some (.finished (.scored 6)) := by decide
example : (proposed.bind (·.resume?)).map (·.phase) = some .playing := by decide

#print axioms Board.mem_component_iff
#print axioms Board.flood_fixed
#print axioms Board.territory_disjoint
#print axioms Board.mem_territory_iff_reachable
#print axioms State.exempt_pass_legal
end Go.Tests
