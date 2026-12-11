/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present5.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present5Part1

/-!
# Presentation for hub size 5

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present5.v`): the skeleton of the presentation script for hub size 5; its holes are
checked in the `Present5Part` modules.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present5

/-- The presentation script for hub size 5, with its subtrees as holes. -/
def skeleton : Script :=
  (.hole 0)

/-- The goals of the holes of `skeleton`. -/
def holes : List ScriptGoal :=
  part1Holes

theorem holes_holds (h : CheckHyps theRedpart theDruleFork) : ∀ g ∈ holes, g.Holds := by
  unfold holes
  exact part1Holes_holds h

theorem skeleton_ok :
    checkScript theRedpart theDruleFork holes c2holes [] (Part.pcons_ 5) (Part.pcons_ 5)
      skeleton = true := by
  decide +kernel

/-- **Hub arity 5 is excluded** (Gonthier's `exclude5`): under the hypotheses `CheckHyps`, no
valid hub has arity 5. -/
theorem arity_ne (h : CheckHyps theRedpart theDruleFork) (G : Hypermap) (x : G.Dart)
    (hx : ValidHub G x) : G.arity x ≠ 5 :=
  arity_ne_of_check h (holes_holds h) c2holes_ok skeleton_ok G x hx

end MetaMathlibExt.FourColor.Present5
