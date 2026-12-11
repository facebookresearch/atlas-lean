/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present11.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present11Part1

/-!
# Presentation for hub size 11

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present11.v`): the skeleton of the presentation script for hub size 11; its holes are
checked in the `Present11Part` modules.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present11

/-- Part of a presentation script. -/
def skeleton_0 : Script :=
  (.split .spoke 8 6 false false (.hole 16) (.split .spoke 4 6 false true (.hole 17) (.split .spoke
    7 6 false false (.hole 18) (.split .spoke 5 6 false true (.hole 19) (.split .spoke 6 6 false
    false (.hole 20) (.split .spoke 2 5 false false (.hole 21) (.split .spoke 3 5 false false
    (.hole 22) (.split .spoke 4 5 false false (.hole 23) (.split .spoke 5 5 false false (.hole 24)
    (.hole 25))))))))))

/-- Part of a presentation script. -/
def skeleton_1 : Script :=
  (.split .spoke 6 6 false false (.hole 31) (.split .spoke 7 6 false false (.hole 32) (.split
    .spoke 8 6 false false (.hole 33) (.split .spoke 9 6 false false (.hole 34) (.split .spoke 10 6
    false false (.hole 35) (.split .spoke 0 5 false true (.split .spoke 1 5 false true (.split
    .spoke 2 5 false false (.hole 36) (.split .spoke 3 5 false false (.hole 37) (.split .spoke 4 5
    false false (.hole 38) (.split .spoke 5 5 false false (.hole 39) (.hole 40))))) (.split .spoke
    10 5 false false (.hole 41) (.split .spoke 2 5 true true (.split .spoke 3 5 true true (.split
    .spoke 4 5 true true (.split .spoke 5 5 true true (.split .spoke 6 5 true false (.hole 42)
    (.hole 43)) (.hole 44)) (.hole 45)) (.hole 46)) (.hole 47)))) (.hole 48)))))))

/-- The presentation script for hub size 11, with its subtrees as holes. -/
def skeleton : Script :=
  (.split .spoke 0 7 false true (.hole 0) (.split .spoke 1 7 false false (.hole 1) (.split .spoke 2
    7 false false (.hole 2) (.split .spoke 3 7 false false (.hole 3) (.split .spoke 4 7 false false
    (.hole 4) (.split .spoke 5 7 false false (.hole 5) (.split .spoke 6 7 false false (.hole 6)
    (.split .spoke 7 7 false false (.hole 7) (.split .spoke 8 7 false false (.hole 8) (.split
    .spoke 9 7 false false (.hole 9) (.split .spoke 10 7 false false (.hole 10) (.split .spoke 0 6
    false true (.split .spoke 1 5 false true (.hole 11) (.split .spoke 10 5 false false (.hole 12)
    (.split .spoke 2 6 false true (.hole 13) (.split .spoke 9 6 false false (.hole 14) (.split
    .spoke 3 6 false true (.hole 15) skeleton_0))))) (.split .spoke 1 6 false false (.hole 26)
    (.split .spoke 2 6 false false (.hole 27) (.split .spoke 3 6 false false (.hole 28) (.split
    .spoke 4 6 false false (.hole 29) (.split .spoke 5 6 false false (.hole 30)
    skeleton_1)))))))))))))))))

/-- The goals of the holes of `skeleton`. -/
def holes : List ScriptGoal :=
  part1Holes

theorem holes_holds (h : CheckHyps theRedpart theDruleFork) : ∀ g ∈ holes, g.Holds := by
  unfold holes
  exact part1Holes_holds h

theorem skeleton_ok :
    checkScript theRedpart theDruleFork holes c2holes [] (Part.pcons_ 11) (Part.pcons_ 11)
      skeleton = true := by
  decide +kernel

/-- **Hub arity 11 is excluded** (Gonthier's `exclude11`): under the hypotheses `CheckHyps`, no
valid hub has arity 11. -/
theorem arity_ne (h : CheckHyps theRedpart theDruleFork) (G : Hypermap) (x : G.Dart)
    (hx : ValidHub G x) : G.arity x ≠ 11 :=
  arity_ne_of_check h (holes_holds h) c2holes_ok skeleton_ok G x hx

end MetaMathlibExt.FourColor.Present11
