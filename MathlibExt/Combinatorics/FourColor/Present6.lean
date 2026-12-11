/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present6.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present6Part1

/-!
# Presentation for hub size 6

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present6.v`): the skeleton of the presentation script for hub size 6; its holes are
checked in the `Present6Part` modules.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present6

/-- The presentation script for hub size 6, with its subtrees as holes. -/
def skeleton : Script :=
  (.split .spoke 0 6 false true (.split .spoke 2 6 false true (.hole 0) (.split .spoke 4 6 false
    false (.hole 1) (.split .spoke 3 6 false false (.hole 2) (.split .spoke 1 6 false true (.hole
    3) (.split .spoke 5 6 false false (.hole 4) (.split .spoke 1 5 true true (.hole 5) (.split
    .spoke 5 5 true false (.hole 6) (.split .spoke 2 5 true true (.hole 7) (.hole 8)))))))))
    (.split .spoke 1 6 false false (.hole 9) (.split .spoke 2 6 false false (.hole 10) (.split
    .spoke 3 6 false false (.hole 11) (.split .spoke 4 6 false false (.hole 12) (.split .spoke 5 6
    false false (.hole 13) (.split .spoke 0 5 true false (.hole 14) (.split .spoke 1 5 true false
    (.hole 15) (.split .spoke 2 5 true false (.hole 16) (.split .spoke 3 5 true false (.hole 17)
    (.split .spoke 4 5 true false (.hole 18) (.split .spoke 5 5 true false (.hole 19) (.split .hat
    0 6 false true (.split .hat 2 6 false true (.split .hat 4 6 false false (.hole 20) (.hole 21))
    (.hole 22)) (.hole 23))))))))))))))

/-- The goals of the holes of `skeleton`. -/
def holes : List ScriptGoal :=
  part1Holes

theorem holes_holds (h : CheckHyps theRedpart theDruleFork) : ∀ g ∈ holes, g.Holds := by
  unfold holes
  exact part1Holes_holds h

theorem skeleton_ok :
    checkScript theRedpart theDruleFork holes c2holes [] (Part.pcons_ 6) (Part.pcons_ 6)
      skeleton = true := by
  decide +kernel

/-- **Hub arity 6 is excluded** (Gonthier's `exclude6`): under the hypotheses `CheckHyps`, no
valid hub has arity 6. -/
theorem arity_ne (h : CheckHyps theRedpart theDruleFork) (G : Hypermap) (x : G.Dart)
    (hx : ValidHub G x) : G.arity x ≠ 6 :=
  arity_ne_of_check h (holes_holds h) c2holes_ok skeleton_ok G x hx

end MetaMathlibExt.FourColor.Present6
