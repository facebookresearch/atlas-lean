/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present10.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present10Part1
public import MathlibExt.Combinatorics.FourColor.Present10Part2
public import MathlibExt.Combinatorics.FourColor.Present10Part3
public import MathlibExt.Combinatorics.FourColor.Present10Part4

/-!
# Presentation for hub size 10

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present10.v`): the skeleton of the presentation script for hub size 10; its holes are
checked in the `Present10Part` modules.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present10

/-- Part of a presentation script. -/
def skeleton_0 : Script :=
  (.split .hat 0 6 false false (.hole 58) (.hole 59))

/-- Part of a presentation script. -/
def skeleton_1 : Script :=
  (.split .hat 5 6 false false (.hole 69) (.hole 70))

/-- The presentation script for hub size 10, with its subtrees as holes. -/
def skeleton : Script :=
  (.split .spoke 9 5 false true (.split .spoke 8 5 false true (.split .spoke 7 5 false true (.split
    .spoke 6 5 false true (.split .spoke 5 5 false true (.split .spoke 4 5 false true (.hole 0)
    (.split .spoke 0 5 false false (.hole 1) (.split .spoke 3 5 false true (.split .spoke 2 5 false
    false (.hole 2) (.hole 3)) (.hole 4)))) (.split .spoke 0 5 false false (.hole 5) (.split .spoke
    4 5 false true (.split .spoke 3 5 false true (.hole 6) (.split .spoke 2 5 false false (.hole 7)
    (.hole 8))) (.split .spoke 1 5 false false (.hole 9) (.split .spoke 3 5 false true (.hole 10)
    (.split .spoke 2 5 false false (.hole 11) (.split .spoke 6 6 false false (.hole 12) (.split
    .spoke 7 6 false false (.hole 13) (.split .spoke 8 6 false false (.hole 14) (.split .spoke 9 6
    false false (.hole 15) (.hole 16))))))))))) (.split .spoke 0 5 false false (.hole 17) (.split
    .spoke 5 5 false true (.split .spoke 4 5 false true (.split .spoke 3 5 false false (.hole 18)
    (.split .spoke 2 5 false false (.hole 19) (.split .spoke 1 5 false false (.hole 20) (.hole
    21)))) (.split .spoke 3 5 false false (.split .spoke 2 5 false false (.hole 22) (.split .spoke
    1 5 false false (.hole 23) (.split .spoke 3 6 false false (.hole 24) (.hole 25)))) (.split
    .spoke 2 5 false false (.hole 26) (.split .spoke 1 5 false false (.hole 27) (.hole 28)))))
    (.split .spoke 1 5 false false (.hole 29) (.split .spoke 4 5 false true (.split .spoke 3 5
    false false (.hole 30) (.hole 31)) (.split .spoke 2 5 false false (.hole 32) (.split .spoke 3 5
    true false (.hole 33) (.split .spoke 3 7 false false (.hole 34) (.split .spoke 7 6 false false
    (.hole 35) (.split .spoke 8 6 false false (.hole 36) (.split .spoke 9 6 false false (.hole 37)
    (.split .hat 8 6 false false (.hole 38) (.split .hat 9 6 false false (.hole 39) (.split .fan1 7
    5 true false (.hole 40) (.hole 41))))))))))))))) (.split .spoke 0 5 false false (.hole 42)
    (.split .spoke 5 5 false true (.split .spoke 4 5 false true (.split .spoke 3 5 false false
    (.hole 43) (.split .spoke 6 5 false false (.hole 44) (.split .spoke 2 5 false true (.split
    .spoke 1 5 false false (.hole 45) (.hole 46)) (.hole 47)))) (.split .spoke 2 5 false false
    (.split .spoke 3 5 false false (.hole 48) (.split .spoke 1 6 false false (.hole 49) (.split
    .spoke 2 7 false false (.hole 50) (.split .spoke 5 7 false false (.hole 51) (.split .spoke 6 6
    false false (.hole 52) (.split .spoke 8 6 false false (.hole 53) (.split .spoke 9 6 false false
    (.hole 54) (.split .hat 8 6 false false (.hole 55) (.split .fan1 8 5 true false (.hole 56)
    (.split .hat 9 6 false false (.hole 57) skeleton_0)))))))))) (.split .spoke 1 5 false true
    (.split .spoke 1 7 false false (.hole 60) (.split .spoke 3 6 false false (.hole 61) (.split
    .spoke 5 7 false false (.hole 62) (.split .spoke 6 6 false false (.hole 63) (.split .spoke 8 7
    false false (.hole 64) (.split .spoke 9 6 false false (.hole 65) (.split .spoke 8 6 false false
    (.hole 66) (.split .spoke 5 6 false false (.hole 67) (.split .hat 1 5 false false (.hole 68)
    skeleton_1))))))))) (.split .spoke 3 5 false false (.split .spoke 6 5 false false (.hole 71)
    (.split .spoke 3 7 false false (.hole 72) (.split .spoke 5 7 false false (.hole 73) (.hole
    74)))) (.hole 75))))) (.split .spoke 2 5 false false (.hole 76) (.split .spoke 3 5 false true
    (.split .spoke 4 5 false false (.split .spoke 1 5 false true (.split .spoke 1 6 false false
    (.hole 77) (.split .spoke 3 6 false false (.hole 78) (.split .spoke 4 6 false false (.hole 79)
    (.hole 80)))) (.split .spoke 6 5 false false (.hole 81) (.split .spoke 3 6 false false (.hole
    82) (.split .spoke 4 6 false false (.hole 83) (.split .spoke 8 6 false false (.hole 84) (.split
    .spoke 9 6 false false (.hole 85) (.hole 86))))))) (.split .spoke 1 6 false false (.hole 87)
    (.split .spoke 3 7 false false (.hole 88) (.split .spoke 6 7 false false (.hole 89) (.split
    .spoke 8 7 false false (.hole 90) (.split .spoke 9 7 false false (.hole 91) (.split .spoke 6 5
    true false (.split .spoke 1 5 false false (.hole 92) (.hole 93)) (.split .spoke 8 6 false false
    (.hole 94) (.split .spoke 1 5 false false (.hole 95) (.hole 96)))))))))) (.split .spoke 4 5
    false false (.hole 97) (.split .spoke 1 5 false true (.split .spoke 1 7 false false (.hole 98)
    (.split .spoke 6 7 false false (.hole 99) (.split .spoke 8 7 false false (.hole 100) (.hole
    101)))) (.hole 102)))))))) (.split .spoke 0 5 false false (.hole 103) (.split .spoke 6 5 false
    true (.split .spoke 5 5 false false (.hole 104) (.split .spoke 7 5 false false (.hole 105)
    (.split .spoke 3 5 false true (.split .spoke 2 5 false false (.hole 106) (.split .spoke 4 5
    false false (.hole 107) (.split .spoke 1 5 false false (.split .spoke 1 6 false false (.hole
    108) (.hole 109)) (.split .spoke 3 7 false false (.hole 110) (.split .spoke 6 7 false false
    (.hole 111) (.split .spoke 9 7 false false (.hole 112) (.split .spoke 6 6 true false (.hole
    113) (.hole 114)))))))) (.hole 115)))) (.split .spoke 2 5 false false (.hole 116) (.split
    .spoke 4 5 false false (.hole 117) (.split .spoke 3 5 false true (.split .spoke 1 5 false true
    (.split .spoke 1 7 false false (.hole 118) (.split .spoke 3 7 false false (.hole 119) (.split
    .spoke 5 7 false false (.hole 120) (.split .spoke 7 7 false false (.hole 121) (.split .spoke 9
    7 false false (.hole 122) (.split .hat 3 5 false true (.split .spoke 1 6 false false (.hole
    123) (.split .spoke 5 6 false true (.hole 124) (.split .spoke 3 6 false false (.hole 125)
    (.hole 126)))) (.hole 127))))))) (.split .spoke 5 5 false true (.hole 128) (.hole 129))) (.hole
    130))))))) (.hole 131))

/-- The goals of the holes of `skeleton`. -/
def holes : List ScriptGoal :=
  part1Holes ++ part2Holes ++ part3Holes ++ part4Holes

theorem holes_holds (h : CheckHyps theRedpart theDruleFork) : ∀ g ∈ holes, g.Holds := by
  unfold holes
  refine ScriptGoal.holds_append ?_ (part4Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part3Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part2Holes_holds h)
  exact part1Holes_holds h

theorem skeleton_ok :
    checkScript theRedpart theDruleFork holes c2holes [] (Part.pcons_ 10) (Part.pcons_ 10)
      skeleton = true := by
  decide +kernel

/-- **Hub arity 10 is excluded** (Gonthier's `exclude10`): under the hypotheses `CheckHyps`, no
valid hub has arity 10. -/
theorem arity_ne (h : CheckHyps theRedpart theDruleFork) (G : Hypermap) (x : G.Dart)
    (hx : ValidHub G x) : G.arity x ≠ 10 :=
  arity_ne_of_check h (holes_holds h) c2holes_ok skeleton_ok G x hx

end MetaMathlibExt.FourColor.Present10
