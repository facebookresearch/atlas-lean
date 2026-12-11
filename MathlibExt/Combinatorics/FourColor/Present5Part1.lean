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

public import MathlibExt.Combinatorics.FourColor.Present5Cuts

/-!
# Presentation for hub size 5, part 1

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present5.v`): subtrees of the presentation script for hub size 5, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present5

/-- Goal of hole 0 of the hub size 5 presentation. -/
def goal0 : ScriptGoal :=
  ([], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))

/-- Hole 0 of the hub size 5 presentation. -/
def hole0 : Script :=
  (.split .spoke 0 5 true true (.split .spoke 1 5 true true (.split .spoke 2 6 true true (.split
    .spoke 2 5 true false .reducible (.split .spoke 3 5 true false .reducible (.split .spoke 4 6
    false false (.hubcap (.two 0 1 0 (.two 2 3 (-6) (.one 4 (-4) .nil)))) (.split .spoke 4 5 false
    false (.hubcap (.two 0 1 0 (.two 2 3 (-7) (.one 4 (-3) .nil)))) .reducible)))) (.split .spoke 4
    6 true false (.similar 0 3 true) (.split .spoke 3 5 false false (.hubcap (.two 0 1 0 (.two 2 3
    (-6) (.one 4 (-4) .nil)))) (.hubcap (.two 0 1 0 (.two 2 3 (-5) (.one 4 (-5) .nil))))))) (.split
    .spoke 4 5 true false (.similar 0 4 false) (.split .spoke 2 5 true true (.split .spoke 1 6 true
    false .reducible (.split .spoke 3 5 true false (.similar 0 2 false) (.split .spoke 3 6 true
    true (.split .spoke 4 6 true false .reducible (.hubcap (.two 0 1 (-4) (.two 2 3 (-2) (.one 4
    (-4) .nil))))) (.split .spoke 4 6 true false (.similar 0 2 true) (.hubcap (.two 0 1 (-4) (.two
    2 3 (-3) (.one 4 (-3) .nil)))))))) (.split .spoke 3 5 true false (.similar 0 4 true) (.split
    .spoke 1 6 false true (.split .spoke 4 6 false false (.hubcap (.two 0 1 (-3) (.two 2 3 (-4)
    (.one 4 (-3) .nil)))) (.hubcap (.two 0 1 (-3) (.two 2 3 (-5) (.one 4 (-2) .nil))))) (.split
    .spoke 4 6 false false (.similar 0 4 true) (.hubcap (.two 0 1 (-2) (.two 2 3 (-6) (.one 4 (-2)
    .nil)))))))))) (.split .spoke 1 5 true false (.similar 0 1 false) (.split .spoke 2 5 true false
    (.similar 0 2 false) (.split .spoke 3 5 true false (.similar 0 3 false) (.split .spoke 4 5 true
    false (.similar 0 4 false) (.hubcap (.two 0 1 (-4) (.two 2 3 (-4) (.one 4 (-2) .nil)))))))))

theorem hole0_ok :
    checkScript theRedpart theDruleFork [] c2holes goal0.1 goal0.2.1 goal0.2.2 hole0 =
      true := by
  decide +kernel

/-- The goals of the holes of part 1. -/
def part1Holes : List ScriptGoal :=
  [goal0]

theorem part1Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part1Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole0_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present5
