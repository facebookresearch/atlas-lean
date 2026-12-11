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

public import MathlibExt.Combinatorics.FourColor.Present6Cuts

/-!
# Presentation for hub size 6, part 1

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present6.v`): subtrees of the presentation script for hub size 6, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present6

/-- Goal of hole 0 of the hub size 6 presentation. -/
def goal0 : ScriptGoal :=
  ([], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))

/-- Hole 0 of the hub size 6 presentation. -/
def hole0 : Script :=
  (.split .spoke 1 5 false false (.split .spoke 4 6 false false (.split .spoke 3 5 false false
    (.split .spoke 5 5 false false (.hubcap (.two 0 1 0 (.two 2 4 0 (.two 3 5 0 .nil)))) (.hubcap
    (.two 0 1 (-1) (.two 2 4 (-1) (.two 3 5 2 .nil))))) (.split .spoke 5 5 false false (.hubcap
    (.two 0 1 0 (.two 2 4 (-2) (.two 3 5 2 .nil)))) (.hubcap (.two 0 1 (-1) (.two 2 4 (-3) (.two 3
    5 4 .nil)))))) (.split .spoke 5 6 false true (.split .spoke 3 6 false false (.split .spoke 4 5
    false false (.hubcap (.two 0 1 0 (.two 2 4 0 (.two 3 5 0 .nil)))) (.hubcap (.two 0 1 0 (.two 2
    4 2 (.two 3 5 (-2) .nil))))) (.split .spoke 3 5 false false (.split .spoke 4 5 false false
    (.hubcap (.two 0 1 0 (.two 2 4 0 (.two 3 5 0 .nil)))) (.hubcap (.two 0 1 0 (.two 2 4 1 (.two 3
    5 (-1) .nil))))) (.split .spoke 4 5 false false (.hubcap (.two 0 1 0 (.two 2 4 (-1) (.two 3 5 1
    .nil)))) (.hubcap (.two 0 1 0 (.two 2 4 0 (.two 3 5 0 .nil))))))) (.split .spoke 3 6 false
    false (.similar 0 3 true) (.split .spoke 5 5 true true (.split .spoke 3 5 true false .reducible
    (.split .spoke 4 5 true false (.hubcap (.two 1 2 (-1) (.two 0 4 0 (.two 3 5 1 .nil)))) (.hubcap
    (.two 1 2 0 (.two 0 4 (-1) (.two 3 5 1 .nil)))))) (.split .spoke 3 5 true false (.similar 0 3
    true) (.split .spoke 4 5 true false (.split .hat 5 6 false true (.hubcap (.two 0 1 (-1) (.two 2
    4 1 (.two 3 5 0 .nil)))) (.split .hat 4 6 false false (.similar 0 3 true) (.hubcap (.two 1 2
    (-1) (.two 0 4 1 (.two 3 5 0 .nil)))))) (.split .hat 5 6 false false (.hubcap (.two 0 1 0 (.two
    2 4 0 (.two 3 5 0 .nil)))) (.split .hat 5 5 true false (.split .fan1 5 6 false false (.hubcap
    (.two 0 1 (-1) (.two 2 4 1 (.two 3 5 0 .nil)))) (.split .fan1 5 5 true false (.hubcap (.two 0 1
    (-2) (.two 2 4 2 (.two 3 5 0 .nil)))) (.hubcap (.two 0 1 (-1) (.two 2 4 1 (.two 3 5 0
    .nil)))))) (.split .fan1 5 6 false false (.hubcap (.two 0 1 0 (.two 2 4 0 (.two 3 5 0 .nil))))
    (.split .fan1 5 5 true false (.split .hat 0 5 true false (.hubcap (.two 0 1 (-2) (.two 2 4 2
    (.two 3 5 0 .nil)))) (.hubcap (.two 0 1 (-1) (.two 2 4 1 (.two 3 5 0 .nil))))) (.split .hat 0 5
    true false (.hubcap (.two 0 1 (-1) (.two 2 4 1 (.two 3 5 0 .nil)))) (.hubcap (.two 0 1 0 (.two
    2 4 0 (.two 3 5 0 .nil))))))))))))))) (.split .spoke 4 6 false false (.split .spoke 3 5 false
    false (.split .spoke 5 5 false false (.hubcap (.two 0 1 1 (.two 2 4 (-1) (.two 3 5 0 .nil))))
    (.hubcap (.two 0 1 0 (.two 2 4 (-2) (.two 3 5 2 .nil))))) (.split .spoke 5 5 false false
    (.hubcap (.two 0 1 1 (.two 2 4 (-3) (.two 3 5 2 .nil)))) (.hubcap (.two 0 1 0 (.two 2 4 (-4)
    (.two 3 5 4 .nil)))))) (.split .spoke 5 6 false true (.split .spoke 3 6 false false (.split
    .spoke 4 5 false false (.hubcap (.two 0 1 1 (.two 2 4 (-1) (.two 3 5 0 .nil)))) (.hubcap (.two
    0 1 1 (.two 2 4 1 (.two 3 5 (-2) .nil))))) (.split .spoke 3 5 false false (.split .spoke 4 5
    false false (.hubcap (.two 0 1 1 (.two 2 4 (-1) (.two 3 5 0 .nil)))) (.hubcap (.two 0 1 1 (.two
    2 4 0 (.two 3 5 (-1) .nil))))) (.split .spoke 4 5 false false (.hubcap (.two 0 1 1 (.two 2 4
    (-2) (.two 3 5 1 .nil)))) (.hubcap (.two 0 1 1 (.two 2 4 (-1) (.two 3 5 0 .nil))))))) (.split
    .spoke 3 6 false false (.similar 0 3 true) (.split .spoke 5 5 true true (.split .spoke 3 5 true
    false .reducible (.split .spoke 4 5 true false (.hubcap (.two 1 2 0 (.two 0 4 (-1) (.two 3 5 1
    .nil)))) (.hubcap (.two 1 2 1 (.two 0 4 (-2) (.two 3 5 1 .nil)))))) (.split .spoke 3 5 true
    false (.similar 0 3 true) (.split .spoke 4 5 true false (.split .hat 5 6 false true (.hubcap
    (.two 0 1 0 (.two 2 4 0 (.two 3 5 0 .nil)))) (.split .hat 4 6 false false (.similar 0 3 true)
    (.hubcap (.two 1 2 0 (.two 0 4 0 (.two 3 5 0 .nil)))))) (.split .hat 5 6 false false (.hubcap
    (.two 0 1 1 (.two 2 4 (-1) (.two 3 5 0 .nil)))) (.split .hat 5 5 true false (.split .fan1 5 6
    false false (.hubcap (.two 0 1 0 (.two 2 4 0 (.two 3 5 0 .nil)))) (.split .fan1 5 5 true false
    (.hubcap (.two 0 1 (-1) (.two 2 4 1 (.two 3 5 0 .nil)))) (.hubcap (.two 0 1 0 (.two 2 4 0 (.two
    3 5 0 .nil)))))) (.split .fan1 5 6 false false (.hubcap (.two 0 1 1 (.two 2 4 (-1) (.two 3 5 0
    .nil)))) (.split .fan1 5 5 true false (.split .hat 0 5 true false (.hubcap (.two 0 1 (-1) (.two
    2 4 1 (.two 3 5 0 .nil)))) (.hubcap (.two 0 1 0 (.two 2 4 0 (.two 3 5 0 .nil))))) (.split .hat
    0 5 true false (.hubcap (.two 0 1 0 (.two 2 4 0 (.two 3 5 0 .nil)))) (.hubcap (.two 0 1 1 (.two
    2 4 (-1) (.two 3 5 0 .nil))))))))))))))))

theorem hole0_ok :
    checkScript theRedpart theDruleFork [] c2holes goal0.1 goal0.2.1 goal0.2.2 hole0 =
      true := by
  decide +kernel

/-- Goal of hole 1 of the hub size 6 presentation. -/
def goal1 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil)))))))

/-- Hole 1 of the hub size 6 presentation. -/
def hole1 : Script :=
  (.similar 0 4 false)

theorem hole1_ok :
    checkScript theRedpart theDruleFork [] c2holes goal1.1 goal1.2.1 goal1.2.2 hole1 =
      true := by
  decide +kernel

/-- Goal of hole 2 of the hub size 6 presentation. -/
def goal2 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr56 .pr59 (.cons .pr79 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 .nil)))))))

/-- Hole 2 of the hub size 6 presentation. -/
def hole2 : Script :=
  (.split .spoke 1 6 false false (.similar 0 1 false) (.split .spoke 5 6 false false (.similar 0 3
    false) (.split .spoke 1 5 true true (.split .spoke 2 5 true false (.split .spoke 4 5 true true
    (.split .spoke 5 5 true false (.split .hat 5 5 true false (.hubcap (.two 0 2 (-3) (.two 1 3
    (-3) (.two 4 5 6 .nil)))) (.hubcap (.two 0 2 (-2) (.two 1 3 (-2) (.two 4 5 4 .nil))))) (.split
    .hat 2 5 true false (.hubcap (.two 0 4 (-2) (.two 3 5 (-4) (.two 1 2 6 .nil)))) (.hubcap (.two
    0 4 (-1) (.two 3 5 (-3) (.two 1 2 4 .nil)))))) (.split .spoke 5 5 true false (.similar 0 2
    true) (.split .hat 2 5 true false (.hubcap (.two 0 4 (-3) (.two 3 5 (-3) (.two 1 2 6 .nil))))
    (.hubcap (.two 0 4 (-2) (.two 3 5 (-2) (.two 1 2 4 .nil))))))) (.split .spoke 4 5 true false
    (.split .spoke 5 5 true false (.split .hat 5 5 true false (.hubcap (.two 0 2 (-4) (.two 1 3
    (-2) (.two 4 5 6 .nil)))) (.hubcap (.two 0 2 (-3) (.two 1 3 (-1) (.two 4 5 4 .nil))))) (.split
    .hat 5 5 true false (.split .hat 4 5 false false (.hubcap (.two 0 2 (-3) (.two 1 3 (-1) (.two 4
    5 4 .nil)))) (.hubcap (.two 0 2 (-3) (.two 1 3 (-2) (.two 4 5 5 .nil))))) (.split .hat 5 6 true
    false (.split .hat 4 5 false false (.hubcap (.two 0 2 (-2) (.two 1 3 0 (.two 4 5 2 .nil))))
    (.hubcap (.two 0 2 (-2) (.two 1 3 (-1) (.two 4 5 3 .nil))))) (.hubcap (.two 0 2 (-2) (.two 1 3
    0 (.two 4 5 2 .nil))))))) (.split .spoke 5 5 true false (.split .hat 5 5 true false (.split
    .hat 0 5 false false (.hubcap (.two 0 2 (-3) (.two 1 3 (-1) (.two 4 5 4 .nil)))) (.hubcap (.two
    0 2 (-4) (.two 1 3 (-1) (.two 4 5 5 .nil))))) (.split .hat 0 5 false false (.hubcap (.two 0 2
    (-2) (.two 1 3 0 (.two 4 5 2 .nil)))) (.split .hat 5 6 false false (.hubcap (.two 0 2 (-2)
    (.two 1 3 0 (.two 4 5 2 .nil)))) (.hubcap (.two 0 2 (-3) (.two 1 3 0 (.two 4 5 3 .nil)))))))
    (.split .hat 2 5 true false (.split .hat 1 5 true false (.hubcap (.two 0 4 (-3) (.two 3 5 (-2)
    (.two 1 2 5 .nil)))) (.hubcap (.two 0 4 (-2) (.two 3 5 (-2) (.two 1 2 4 .nil))))) (.split .hat
    2 6 false false (.hubcap (.two 0 4 (-1) (.two 3 5 (-1) (.two 1 2 2 .nil)))) (.split .hat 1 5
    true false (.hubcap (.two 0 4 (-2) (.two 3 5 (-1) (.two 1 2 3 .nil)))) (.hubcap (.two 0 4 (-1)
    (.two 3 5 (-1) (.two 1 2 2 .nil)))))))))) (.split .spoke 2 5 true false (.similar 0 2 true)
    (.split .spoke 4 5 true false (.similar 0 3 false) (.split .spoke 5 5 true false (.similar 0 5
    true) (.split .hat 2 6 false false (.hubcap (.two 0 4 0 (.two 3 5 0 (.two 1 2 0 .nil))))
    (.split .hat 2 5 true false (.split .fan1 1 5 true true (.hubcap (.two 0 4 (-2) (.two 3 5 (-1)
    (.two 1 2 3 .nil)))) (.split .fan1 2 5 true false (.similar 0 2 true) (.hubcap (.two 0 4 (-1)
    (.two 3 5 (-1) (.two 1 2 2 .nil)))))) (.split .fan1 1 5 true true (.split .hat 1 5 true false
    (.hubcap (.two 0 4 (-2) (.two 3 5 0 (.two 1 2 2 .nil)))) (.hubcap (.two 0 4 (-1) (.two 3 5 0
    (.two 1 2 1 .nil))))) (.split .fan1 2 5 true false (.similar 0 2 true) (.split .fan1 1 6 false
    true (.split .fan1 2 6 false false (.hubcap (.two 0 4 0 (.two 3 5 0 (.two 1 2 0 .nil))))
    (.split .hat 3 5 false false (.hubcap (.two 0 4 0 (.two 3 5 0 (.two 1 2 0 .nil)))) (.hubcap
    (.two 0 4 0 (.two 3 5 (-1) (.two 1 2 1 .nil)))))) (.split .fan1 2 6 false false (.similar 0 2
    true) (.split .hat 1 5 true true (.hubcap (.two 0 4 (-1) (.two 3 5 0 (.two 1 2 1 .nil))))
    (.split .hat 3 5 true false (.similar 0 2 true) (.hubcap (.two 0 4 0 (.two 3 5 0 (.two 1 2 0
    .nil))))))))))))))))))

theorem hole2_ok :
    checkScript theRedpart theDruleFork [] c2holes goal2.1 goal2.2.1 goal2.2.2 hole2 =
      true := by
  decide +kernel

/-- Goal of hole 3 of the hub size 6 presentation. -/
def goal3 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr79
    .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 .nil)))))))

/-- Hole 3 of the hub size 6 presentation. -/
def hole3 : Script :=
  (.split .spoke 5 6 false false (.similar 0 5 false) (.split .spoke 2 5 true true (.split .spoke 4
    5 true false .reducible (.split .spoke 5 5 true false .reducible (.split .spoke 3 5 true false
    (.hubcap (.two 2 4 1 (.two 1 3 0 (.two 0 5 (-1) .nil)))) (.hubcap (.two 2 4 1 (.two 1 3 (-1)
    (.two 0 5 0 .nil))))))) (.split .spoke 5 5 true false (.similar 0 4 true) (.split .spoke 3 5
    true true (.split .spoke 4 5 true false (.hubcap (.two 0 1 (-2) (.two 2 4 1 (.two 3 5 1
    .nil)))) (.split .hat 3 5 false false (.hubcap (.two 0 1 (-1) (.two 2 4 0 (.two 3 5 1 .nil))))
    (.hubcap (.two 3 1 1 (.two 2 4 0 (.two 0 5 (-1) .nil)))))) (.split .spoke 4 5 true false
    (.similar 0 4 true) (.split .hat 3 6 false true (.split .hat 4 6 false false (.hubcap (.two 0 4
    0 (.two 1 2 0 (.two 3 5 0 .nil)))) (.split .hat 4 5 true false (.split .fan1 3 5 false false
    (.hubcap (.two 0 4 1 (.two 1 2 (-1) (.two 3 5 0 .nil)))) (.hubcap (.two 0 4 2 (.two 1 2 (-2)
    (.two 3 5 0 .nil))))) (.split .fan1 3 5 true false (.hubcap (.two 0 4 1 (.two 1 2 (-1) (.two 3
    5 0 .nil)))) (.hubcap (.two 0 4 0 (.two 1 2 0 (.two 3 5 0 .nil))))))) (.split .hat 5 6 false
    false (.similar 0 4 true) (.split .hat 4 6 false false (.split .hat 3 5 true false (.split
    .fan1 2 5 true false (.hubcap (.two 0 4 (-1) (.two 3 5 2 (.two 1 2 (-1) .nil)))) (.split .fan1
    3 5 true false (.hubcap (.two 0 4 (-2) (.two 3 5 1 (.two 1 2 1 .nil)))) (.hubcap (.two 0 4 (-1)
    (.two 3 5 1 (.two 1 2 0 .nil)))))) (.split .fan1 2 5 true false (.split .hat 2 5 true false
    (.hubcap (.two 0 4 0 (.two 3 5 2 (.two 1 2 (-2) .nil)))) (.hubcap (.two 0 4 0 (.two 3 5 1 (.two
    1 2 (-1) .nil))))) (.split .fan1 3 5 true false (.hubcap (.two 0 4 (-1) (.two 3 5 0 (.two 1 2 1
    .nil)))) (.split .fan1 2 6 false false (.hubcap (.two 0 4 0 (.two 3 5 0 (.two 1 2 0 .nil))))
    (.split .hat 2 5 true false (.hubcap (.two 0 4 0 (.two 3 5 1 (.two 1 2 (-1) .nil)))) (.hubcap
    (.two 0 4 0 (.two 3 5 0 (.two 1 2 0 .nil))))))))) (.split .hat 5 5 true true (.split .hat 3 5
    true false .reducible (.split .fan1 2 5 true false (.split .hat 2 5 true false (.hubcap (.two 0
    4 0 (.two 3 5 2 (.two 1 2 (-2) .nil)))) (.hubcap (.two 0 4 0 (.two 3 5 1 (.two 1 2 (-1)
    .nil))))) (.split .fan1 2 6 false false (.hubcap (.two 0 4 0 (.two 3 5 0 (.two 1 2 0 .nil))))
    (.split .hat 2 5 true false (.hubcap (.two 0 4 0 (.two 3 5 1 (.two 1 2 (-1) .nil)))) (.hubcap
    (.two 0 4 0 (.two 3 5 0 (.two 1 2 0 .nil)))))))) (.split .hat 3 5 true false (.similar 0 4
    true) (.split .fan1 3 6 false true (.split .hat 4 5 false false (.split .fan1 2 6 false false
    (.hubcap (.two 0 4 0 (.two 3 5 0 (.two 1 2 0 .nil)))) (.split .fan1 2 5 false false (.split
    .hat 2 5 false false (.hubcap (.two 0 4 0 (.two 3 5 0 (.two 1 2 0 .nil)))) (.hubcap (.two 0 4 0
    (.two 3 5 1 (.two 1 2 (-1) .nil))))) (.split .hat 2 5 false false (.hubcap (.two 0 4 0 (.two 3
    5 1 (.two 1 2 (-1) .nil)))) (.hubcap (.two 0 4 0 (.two 3 5 2 (.two 1 2 (-2) .nil))))))) (.split
    .fan1 2 6 false false (.hubcap (.two 0 4 1 (.two 3 5 0 (.two 1 2 (-1) .nil)))) (.split .fan1 2
    5 false false (.split .hat 2 5 false false (.hubcap (.two 0 4 1 (.two 3 5 0 (.two 1 2 (-1)
    .nil)))) (.hubcap (.two 0 4 1 (.two 3 5 1 (.two 1 2 (-2) .nil))))) (.split .hat 2 5 false false
    (.hubcap (.two 0 4 1 (.two 3 5 1 (.two 1 2 (-2) .nil)))) (.hubcap (.two 0 4 1 (.two 3 5 2 (.two
    1 2 (-3) .nil)))))))) (.split .fan1 4 6 false false (.similar 0 4 true) (.split .fan1 2 6 false
    false (.hubcap (.two 0 4 0 (.two 3 5 0 (.two 1 2 0 .nil)))) (.split .fan1 2 5 false false
    (.split .hat 2 5 false false (.hubcap (.two 0 4 0 (.two 3 5 0 (.two 1 2 0 .nil)))) (.hubcap
    (.two 0 4 0 (.two 3 5 1 (.two 1 2 (-1) .nil))))) (.split .hat 2 5 false false (.hubcap (.two 0
    4 0 (.two 3 5 1 (.two 1 2 (-1) .nil)))) (.hubcap (.two 0 4 0 (.two 3 5 2 (.two 1 2 (-2)
    .nil)))))))))))))))))))

theorem hole3_ok :
    checkScript theRedpart theDruleFork [] c2holes goal3.1 goal3.2.1 goal3.2.2 hole3 =
      true := by
  decide +kernel

/-- Goal of hole 4 of the hub size 6 presentation. -/
def goal4 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))], (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil)))))),
    (.cons .pr79 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr79 .pr59 .nil)))))))

/-- Hole 4 of the hub size 6 presentation. -/
def hole4 : Script :=
  (.similar 0 5 true)

theorem hole4_ok :
    checkScript theRedpart theDruleFork [] c2holes goal4.1 goal4.2.1 goal4.2.2 hole4 =
      true := by
  decide +kernel

/-- Goal of hole 5 of the hub size 6 presentation. -/
def goal5 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))], (.cons .pr79 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 .nil)))))))

/-- Hole 5 of the hub size 6 presentation. -/
def hole5 : Script :=
  (.split .spoke 3 5 true false .reducible (.split .spoke 4 5 true false .reducible (.split .spoke
    5 5 true false .reducible (.split .hat 5 5 true false .reducible (.split .spoke 2 5 true false
    (.hubcap (.two 0 2 0 (.two 1 3 1 (.two 4 5 (-1) .nil)))) (.split .hat 5 6 false false (.hubcap
    (.two 0 2 (-1) (.two 1 3 1 (.two 4 5 0 .nil)))) (.split .fan1 4 5 true false (.hubcap (.two 0 2
    (-1) (.two 1 3 0 (.two 4 5 1 .nil)))) (.split .fan1 5 6 false false (.hubcap (.two 0 2 (-1)
    (.two 1 3 1 (.two 4 5 0 .nil)))) (.split .fan1 5 5 true false .reducible (.split .hat 0 5 false
    false (.hubcap (.two 0 2 (-1) (.two 1 3 1 (.two 4 5 0 .nil)))) (.hubcap (.two 0 2 (-2) (.two 1
    3 1 (.two 4 5 1 .nil))))))))))))))

theorem hole5_ok :
    checkScript theRedpart theDruleFork [] c2holes goal5.1 goal5.2.1 goal5.2.2 hole5 =
      true := by
  decide +kernel

/-- Goal of hole 6 of the hub size 6 presentation. -/
def goal6 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr56 .pr59 (.cons
    .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 .nil)))))))

/-- Hole 6 of the hub size 6 presentation. -/
def hole6 : Script :=
  (.similar 0 5 true)

theorem hole6_ok :
    checkScript theRedpart theDruleFork [] c2holes goal6.1 goal6.2.1 goal6.2.2 hole6 =
      true := by
  decide +kernel

/-- Goal of hole 7 of the hub size 6 presentation. -/
def goal7 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons
    .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr59 .nil)))))))

/-- Hole 7 of the hub size 6 presentation. -/
def hole7 : Script :=
  (.split .spoke 4 5 true false .reducible (.split .spoke 3 5 true false (.hubcap (.two 0 5 (-2)
    (.two 1 3 1 (.two 2 4 1 .nil)))) (.split .hat 2 6 false false (.hubcap (.two 0 5 (-1) (.two 1 3
    0 (.two 2 4 1 .nil)))) (.hubcap (.two 0 2 1 (.two 1 3 0 (.two 4 5 (-1) .nil)))))))

theorem hole7_ok :
    checkScript theRedpart theDruleFork [] c2holes goal7.1 goal7.2.1 goal7.2.2 hole7 =
      true := by
  decide +kernel

/-- Goal of hole 8 of the hub size 6 presentation. -/
def goal8 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr79
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))),
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr66
    .pr59 (.cons .pr66 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr59 .nil)))))))

/-- Hole 8 of the hub size 6 presentation. -/
def hole8 : Script :=
  (.split .spoke 4 5 true false (.similar 0 5 true) (.split .spoke 3 5 true false (.split .hat 3 6
    false false (.hubcap (.two 0 1 (-1) (.two 2 4 0 (.two 3 5 1 .nil)))) (.hubcap (.two 0 5 (-1)
    (.two 1 3 1 (.two 2 4 0 .nil))))) (.split .hat 2 5 true true (.split .hat 5 5 true false
    (.hubcap (.two 0 2 (-1) (.two 1 3 (-1) (.two 4 5 2 .nil)))) (.split .hat 5 6 false false
    (.split .hat 4 5 true false .reducible (.split .hat 4 6 false false (.hubcap (.two 0 2 0 (.two
    1 3 0 (.two 4 5 0 .nil)))) (.split .fan1 4 5 true false (.hubcap (.two 0 2 0 (.two 1 3 1 (.two
    4 5 (-1) .nil)))) (.hubcap (.two 0 2 0 (.two 1 3 0 (.two 4 5 0 .nil))))))) (.split .fan1 5 5
    true false .reducible (.split .fan1 5 6 false false (.hubcap (.two 0 2 0 (.two 1 3 0 (.two 4 5
    0 .nil)))) (.split .hat 0 5 false false (.hubcap (.two 0 2 0 (.two 1 3 0 (.two 4 5 0 .nil))))
    (.hubcap (.two 0 2 (-1) (.two 1 3 0 (.two 4 5 1 .nil))))))))) (.split .hat 5 5 true false
    (.similar 0 5 true) (.split .hat 3 5 true true (.split .fan1 2 5 true false (.split .fan1 3 5
    true false (.hubcap (.two 0 4 (-2) (.two 1 2 0 (.two 3 5 2 .nil)))) (.hubcap (.two 0 4 (-1)
    (.two 1 2 (-1) (.two 3 5 2 .nil))))) (.split .fan1 3 5 true false (.split .hat 2 6 false false
    (.hubcap (.two 0 4 (-2) (.two 1 2 1 (.two 3 5 1 .nil)))) (.split .fan1 1 5 true false
    .reducible (.split .fan1 1 6 false false (.hubcap (.two 0 4 (-2) (.two 1 2 1 (.two 3 5 1
    .nil)))) (.split .hat 1 5 false false (.hubcap (.two 0 4 (-2) (.two 1 2 1 (.two 3 5 1 .nil))))
    (.hubcap (.two 0 4 (-3) (.two 1 2 2 (.two 3 5 1 .nil)))))))) (.split .hat 2 6 false false
    (.hubcap (.two 0 4 (-1) (.two 1 2 0 (.two 3 5 1 .nil)))) (.split .fan1 1 5 true false
    .reducible (.split .fan1 1 6 false false (.hubcap (.two 0 4 (-1) (.two 1 2 0 (.two 3 5 1
    .nil)))) (.split .hat 1 5 false false (.hubcap (.two 0 4 (-1) (.two 1 2 0 (.two 3 5 1 .nil))))
    (.hubcap (.two 0 4 (-2) (.two 1 2 1 (.two 3 5 1 .nil)))))))))) (.split .hat 4 5 true false
    (.similar 0 5 true) (.split .hat 3 6 false true (.split .hat 4 6 false false (.split .hat 2 6
    false true (.hubcap (.two 0 4 0 (.two 1 2 0 (.two 3 5 0 .nil)))) (.split .hat 5 6 false false
    (.similar 0 5 true) (.split .fan1 4 5 true false (.hubcap (.two 0 2 0 (.two 1 3 (-1) (.two 4 5
    1 .nil)))) (.split .fan1 5 6 false false (.hubcap (.two 0 2 0 (.two 1 3 0 (.two 4 5 0 .nil))))
    (.split .fan1 5 5 true false (.split .hat 0 5 true false (.hubcap (.two 0 2 (-2) (.two 1 3 0
    (.two 4 5 2 .nil)))) (.hubcap (.two 0 2 (-1) (.two 1 3 0 (.two 4 5 1 .nil))))) (.split .hat 0 5
    true false (.hubcap (.two 0 2 (-1) (.two 1 3 0 (.two 4 5 1 .nil)))) (.hubcap (.two 0 2 0 (.two
    1 3 0 (.two 4 5 0 .nil)))))))))) (.split .hat 5 6 false false (.split .fan1 3 5 false false
    (.split .fan1 4 5 false false (.hubcap (.two 0 2 0 (.two 1 3 0 (.two 4 5 0 .nil)))) (.hubcap
    (.two 0 2 0 (.two 1 3 1 (.two 4 5 (-1) .nil))))) (.split .fan1 4 5 false false (.hubcap (.two 0
    2 (-1) (.two 1 3 0 (.two 4 5 1 .nil)))) (.hubcap (.two 0 2 (-1) (.two 1 3 1 (.two 4 5 0
    .nil)))))) (.split .fan1 3 5 true false (.split .fan1 5 5 true false (.hubcap (.two 0 2 (-2)
    (.two 1 3 0 (.two 4 5 2 .nil)))) (.hubcap (.two 0 2 (-1) (.two 1 3 0 (.two 4 5 1 .nil)))))
    (.split .fan1 5 6 false false (.hubcap (.two 0 2 0 (.two 1 3 0 (.two 4 5 0 .nil)))) (.split
    .fan1 5 5 true false (.split .hat 0 5 true false (.hubcap (.two 0 2 (-2) (.two 1 3 0 (.two 4 5
    2 .nil)))) (.hubcap (.two 0 2 (-1) (.two 1 3 0 (.two 4 5 1 .nil))))) (.split .hat 0 5 true
    false (.hubcap (.two 0 2 (-1) (.two 1 3 0 (.two 4 5 1 .nil)))) (.hubcap (.two 0 2 0 (.two 1 3 0
    (.two 4 5 0 .nil)))))))))) (.split .hat 4 6 false false (.similar 0 5 true) (.split .hat 5 6
    false true (.split .fan1 4 5 false false (.hubcap (.two 0 2 0 (.two 1 3 0 (.two 4 5 0 .nil))))
    (.hubcap (.two 0 2 0 (.two 1 3 1 (.two 4 5 (-1) .nil))))) (.split .hat 2 6 false false
    (.similar 0 5 true) (.split .fan1 5 6 false false (.hubcap (.two 0 2 0 (.two 1 3 0 (.two 4 5 0
    .nil)))) (.split .fan1 5 5 true false (.split .hat 0 5 true false (.hubcap (.two 0 2 (-2) (.two
    1 3 0 (.two 4 5 2 .nil)))) (.hubcap (.two 0 2 (-1) (.two 1 3 0 (.two 4 5 1 .nil))))) (.split
    .hat 0 5 true false (.hubcap (.two 0 2 (-1) (.two 1 3 0 (.two 4 5 1 .nil)))) (.hubcap (.two 0 2
    0 (.two 1 3 0 (.two 4 5 0 .nil)))))))))))))))))

theorem hole8_ok :
    checkScript theRedpart theDruleFork [] c2holes goal8.1 goal8.2.1 goal8.2.2 hole8 =
      true := by
  decide +kernel

/-- Goal of hole 9 of the hub size 6 presentation. -/
def goal9 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr56 .pr59 (.cons .pr79
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))

/-- Hole 9 of the hub size 6 presentation. -/
def hole9 : Script :=
  (.similar 0 1 false)

theorem hole9_ok :
    checkScript theRedpart theDruleFork [] c2holes goal9.1 goal9.2.1 goal9.2.2 hole9 =
      true := by
  decide +kernel

/-- Goal of hole 10 of the hub size 6 presentation. -/
def goal10 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr56 .pr59 (.cons .pr56
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))

/-- Hole 10 of the hub size 6 presentation. -/
def hole10 : Script :=
  (.similar 0 2 false)

theorem hole10_ok :
    checkScript theRedpart theDruleFork [] c2holes goal10.1 goal10.2.1 goal10.2.2 hole10 =
      true := by
  decide +kernel

/-- Goal of hole 11 of the hub size 6 presentation. -/
def goal11 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr56 .pr59 (.cons .pr56
    .pr59 (.cons .pr56 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))

/-- Hole 11 of the hub size 6 presentation. -/
def hole11 : Script :=
  (.similar 0 3 false)

theorem hole11_ok :
    checkScript theRedpart theDruleFork [] c2holes goal11.1 goal11.2.1 goal11.2.2 hole11 =
      true := by
  decide +kernel

/-- Goal of hole 12 of the hub size 6 presentation. -/
def goal12 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr56 .pr59 (.cons .pr56
    .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil)))))))

/-- Hole 12 of the hub size 6 presentation. -/
def hole12 : Script :=
  (.similar 0 4 false)

theorem hole12_ok :
    checkScript theRedpart theDruleFork [] c2holes goal12.1 goal12.2.1 goal12.2.2 hole12 =
      true := by
  decide +kernel

/-- Goal of hole 13 of the hub size 6 presentation. -/
def goal13 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil)))))), (.cons .pr56 .pr59 (.cons .pr56
    .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr79 .pr59 .nil)))))))

/-- Hole 13 of the hub size 6 presentation. -/
def hole13 : Script :=
  (.similar 0 5 false)

theorem hole13_ok :
    checkScript theRedpart theDruleFork [] c2holes goal13.1 goal13.2.1 goal13.2.2 hole13 =
      true := by
  decide +kernel

/-- Goal of hole 14 of the hub size 6 presentation. -/
def goal14 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 .nil)))))))

/-- Hole 14 of the hub size 6 presentation. -/
def hole14 : Script :=
  .reducible

theorem hole14_ok :
    checkScript theRedpart theDruleFork [] c2holes goal14.1 goal14.2.1 goal14.2.2 hole14 =
      true := by
  decide +kernel

/-- Goal of hole 15 of the hub size 6 presentation. -/
def goal15 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr66 .pr59 (.cons .pr55
    .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 .nil)))))))

/-- Hole 15 of the hub size 6 presentation. -/
def hole15 : Script :=
  .reducible

theorem hole15_ok :
    checkScript theRedpart theDruleFork [] c2holes goal15.1 goal15.2.1 goal15.2.2 hole15 =
      true := by
  decide +kernel

/-- Goal of hole 16 of the hub size 6 presentation. -/
def goal16 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr66 .pr59 (.cons .pr66
    .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 .nil)))))))

/-- Hole 16 of the hub size 6 presentation. -/
def hole16 : Script :=
  .reducible

theorem hole16_ok :
    checkScript theRedpart theDruleFork [] c2holes goal16.1 goal16.2.1 goal16.2.2 hole16 =
      true := by
  decide +kernel

/-- Goal of hole 17 of the hub size 6 presentation. -/
def goal17 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr66 .pr59 (.cons .pr66
    .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 .nil)))))))

/-- Hole 17 of the hub size 6 presentation. -/
def hole17 : Script :=
  .reducible

theorem hole17_ok :
    checkScript theRedpart theDruleFork [] c2holes goal17.1 goal17.2.1 goal17.2.2 hole17 =
      true := by
  decide +kernel

/-- Goal of hole 18 of the hub size 6 presentation. -/
def goal18 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr66 .pr59 (.cons .pr66
    .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 .nil)))))))

/-- Hole 18 of the hub size 6 presentation. -/
def hole18 : Script :=
  .reducible

theorem hole18_ok :
    checkScript theRedpart theDruleFork [] c2holes goal18.1 goal18.2.1 goal18.2.2 hole18 =
      true := by
  decide +kernel

/-- Goal of hole 19 of the hub size 6 presentation. -/
def goal19 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))), (.cons .pr66 .pr59 (.cons .pr66
    .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))

/-- Hole 19 of the hub size 6 presentation. -/
def hole19 : Script :=
  .reducible

theorem hole19_ok :
    checkScript theRedpart theDruleFork [] c2holes goal19.1 goal19.2.1 goal19.2.2 hole19 =
      true := by
  decide +kernel

/-- Goal of hole 20 of the hub size 6 presentation. -/
def goal20 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons
    .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil)))))), (.cons .pr66 .pr79 (.cons .pr66
    .pr59 (.cons .pr66 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr79 (.cons .pr66 .pr59 .nil)))))))

/-- Hole 20 of the hub size 6 presentation. -/
def hole20 : Script :=
  (.split .hat 1 6 false true (.split .hat 5 6 false false (.hubcap (.two 0 5 0 (.two 1 3 0 (.two 2
    4 0 .nil)))) (.split .hat 5 5 true false (.split .fan1 4 5 true false (.hubcap (.two 0 5 1
    (.two 1 3 (-2) (.two 2 4 1 .nil)))) (.split .fan1 5 5 true false (.hubcap (.two 0 5 (-1) (.two
    1 3 (-1) (.two 2 4 2 .nil)))) (.hubcap (.two 0 5 0 (.two 1 3 (-1) (.two 2 4 1 .nil))))))
    (.split .fan1 4 5 true false (.hubcap (.two 0 5 1 (.two 1 3 (-1) (.two 2 4 0 .nil)))) (.split
    .fan1 5 5 true false (.hubcap (.two 0 5 (-1) (.two 1 3 0 (.two 2 4 1 .nil)))) (.hubcap (.two 0
    5 0 (.two 1 3 0 (.two 2 4 0 .nil)))))))) (.split .hat 5 6 false false (.similar 0 0 true)
    (.split .hat 1 5 true true (.split .fan1 0 5 true false (.split .fan1 4 5 true false (.hubcap
    (.two 0 5 0 (.two 1 3 1 (.two 2 4 (-1) .nil)))) (.split .fan1 5 5 true false (.hubcap (.two 0 5
    (-2) (.two 1 3 2 (.two 2 4 0 .nil)))) (.hubcap (.two 0 5 (-1) (.two 1 3 2 (.two 2 4 (-1)
    .nil)))))) (.split .fan1 1 5 true false (.split .fan1 4 5 true false (.hubcap (.two 0 5 2 (.two
    1 3 0 (.two 2 4 (-2) .nil)))) (.split .fan1 5 5 true false (.hubcap (.two 0 5 0 (.two 1 3 1
    (.two 2 4 (-1) .nil)))) (.hubcap (.two 0 5 1 (.two 1 3 1 (.two 2 4 (-2) .nil)))))) (.split
    .fan1 4 5 true false (.hubcap (.two 0 5 1 (.two 1 3 0 (.two 2 4 (-1) .nil)))) (.split .fan1 5 5
    true false (.hubcap (.two 0 5 (-1) (.two 1 3 1 (.two 2 4 0 .nil)))) (.hubcap (.two 0 5 0 (.two
    1 3 1 (.two 2 4 (-1) .nil)))))))) (.split .hat 5 5 true false (.similar 0 0 true) (.split .fan1
    0 5 true true (.split .fan1 4 5 true false (.hubcap (.two 0 5 0 (.two 1 3 0 (.two 2 4 0
    .nil)))) (.split .fan1 5 5 true false (.hubcap (.two 0 5 (-2) (.two 1 3 1 (.two 2 4 1 .nil))))
    (.hubcap (.two 0 5 (-1) (.two 1 3 1 (.two 2 4 0 .nil)))))) (.split .fan1 5 5 true false
    (.similar 0 0 true) (.split .fan1 1 5 true true (.split .fan1 4 5 true false (.hubcap (.two 0 5
    2 (.two 1 3 (-1) (.two 2 4 (-1) .nil)))) (.hubcap (.two 0 5 1 (.two 1 3 0 (.two 2 4 (-1)
    .nil))))) (.split .fan1 4 5 true false (.similar 0 0 true) (.hubcap (.two 0 5 0 (.two 1 3 0
    (.two 2 4 0 .nil))))))))))))

theorem hole20_ok :
    checkScript theRedpart theDruleFork [] c2holes goal20.1 goal20.2.1 goal20.2.2 hole20 =
      true := by
  decide +kernel

/-- Goal of hole 21 of the hub size 6 presentation. -/
def goal21 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))), (.cons .pr66 .pr79 (.cons .pr66
    .pr59 (.cons .pr66 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr59 .nil)))))))

/-- Hole 21 of the hub size 6 presentation. -/
def hole21 : Script :=
  (.split .hat 3 6 false true (.split .hat 5 6 false false (.split .hat 4 5 true false (.split
    .fan1 4 5 true false (.hubcap (.two 0 2 (-1) (.two 1 5 (-2) (.two 3 4 3 .nil)))) (.split .fan1
    3 5 true false (.hubcap (.two 0 2 (-2) (.two 1 5 (-1) (.two 3 4 3 .nil)))) (.hubcap (.two 0 2
    (-1) (.two 1 5 (-1) (.two 3 4 2 .nil)))))) (.split .fan1 4 5 true false (.hubcap (.two 0 2 0
    (.two 1 5 (-1) (.two 3 4 1 .nil)))) (.split .fan1 3 5 true false (.hubcap (.two 0 2 (-1) (.two
    1 5 0 (.two 3 4 1 .nil)))) (.hubcap (.two 0 2 0 (.two 1 5 0 (.two 3 4 0 .nil))))))) (.split
    .hat 4 5 true false (.split .fan1 3 5 true false (.split .fan1 5 5 true false (.hubcap (.two 0
    2 (-3) (.two 1 5 (-1) (.two 3 4 4 .nil)))) (.hubcap (.two 0 2 (-2) (.two 1 5 (-1) (.two 3 4 3
    .nil))))) (.split .fan1 5 5 true false (.hubcap (.two 0 2 (-2) (.two 1 5 (-1) (.two 3 4 3
    .nil)))) (.hubcap (.two 0 2 (-1) (.two 1 5 (-1) (.two 3 4 2 .nil)))))) (.split .hat 5 5 true
    false (.split .fan1 3 5 true false (.split .fan1 5 5 true false (.hubcap (.two 0 2 (-3) (.two 1
    5 1 (.two 3 4 2 .nil)))) (.hubcap (.two 0 2 (-2) (.two 1 5 1 (.two 3 4 1 .nil))))) (.split
    .fan1 5 5 true false (.hubcap (.two 0 2 (-2) (.two 1 5 1 (.two 3 4 1 .nil)))) (.hubcap (.two 0
    2 (-1) (.two 1 5 1 (.two 3 4 0 .nil)))))) (.split .fan1 3 5 true false (.split .fan1 5 5 true
    false (.hubcap (.two 0 2 (-2) (.two 1 5 0 (.two 3 4 2 .nil)))) (.hubcap (.two 0 2 (-1) (.two 1
    5 0 (.two 3 4 1 .nil))))) (.split .fan1 5 5 true false (.hubcap (.two 0 2 (-1) (.two 1 5 0
    (.two 3 4 1 .nil)))) (.hubcap (.two 0 2 0 (.two 1 5 0 (.two 3 4 0 .nil))))))))) (.split .hat 5
    6 false false (.similar 0 4 true) (.split .hat 3 5 true true (.split .fan1 2 5 true false
    (.split .fan1 5 5 true false (.hubcap (.two 0 2 0 (.two 1 5 (-2) (.two 3 4 2 .nil)))) (.hubcap
    (.two 0 2 1 (.two 1 5 (-2) (.two 3 4 1 .nil))))) (.split .fan1 5 5 true false (.hubcap (.two 0
    2 0 (.two 1 5 (-1) (.two 3 4 1 .nil)))) (.hubcap (.two 0 2 1 (.two 1 5 (-1) (.two 3 4 0
    .nil)))))) (.split .hat 5 5 true false (.similar 0 4 true) (.split .fan1 2 5 true true (.split
    .fan1 5 5 true false (.hubcap (.two 0 2 (-1) (.two 1 5 (-1) (.two 3 4 2 .nil)))) (.split .hat 4
    5 true false (.hubcap (.two 0 2 (-1) (.two 1 5 (-2) (.two 3 4 3 .nil)))) (.hubcap (.two 0 2 0
    (.two 1 5 (-1) (.two 3 4 1 .nil)))))) (.split .fan1 5 5 true false (.similar 0 4 true) (.split
    .hat 4 5 true false (.hubcap (.two 0 2 (-1) (.two 1 5 (-1) (.two 3 4 2 .nil)))) (.hubcap (.two
    0 2 0 (.two 1 5 0 (.two 3 4 0 .nil)))))))))))

theorem hole21_ok :
    checkScript theRedpart theDruleFork [] c2holes goal21.1 goal21.2.1 goal21.2.2 hole21 =
      true := by
  decide +kernel

/-- Goal of hole 22 of the hub size 6 presentation. -/
def goal22 : ScriptGoal :=
  ([(.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr79 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))),
    (.cons .pr66 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 .nil)))))))

/-- Hole 22 of the hub size 6 presentation. -/
def hole22 : Script :=
  (.split .hat 4 6 false false (.similar 0 4 false) (.split .hat 1 6 false true (.split .hat 3 6
    false false (.similar 0 1 false) (.split .hat 5 6 false false (.similar 0 5 false) (.split .hat
    2 5 true true (.split .fan1 1 5 true false (.hubcap (.two 0 4 (-2) (.two 1 2 3 (.two 3 5 (-1)
    .nil)))) (.hubcap (.two 0 4 (-1) (.two 1 2 2 (.two 3 5 (-1) .nil))))) (.split .hat 5 5 true
    false (.similar 0 5 true) (.split .fan1 1 5 true true (.split .fan1 5 5 true false (.hubcap
    (.two 0 5 (-2) (.two 1 3 0 (.two 2 4 2 .nil)))) (.split .hat 4 5 true false (.hubcap (.two 0 5
    (-2) (.two 1 3 1 (.two 2 4 1 .nil)))) (.hubcap (.two 0 5 (-1) (.two 1 3 0 (.two 2 4 1
    .nil)))))) (.split .fan1 5 5 true false (.similar 0 5 true) (.split .hat 4 5 true false
    (.hubcap (.two 0 5 (-1) (.two 1 3 1 (.two 2 4 0 .nil)))) (.hubcap (.two 0 5 0 (.two 1 3 0 (.two
    2 4 0 .nil))))))))))) (.split .hat 5 6 false false (.similar 0 0 true) (.split .hat 1 5 true
    true (.split .hat 4 5 true false (.hubcap (.two 0 5 (-1) (.two 1 3 2 (.two 2 4 (-1) .nil))))
    (.split .fan1 0 5 true false (.hubcap (.two 0 5 (-1) (.two 1 3 2 (.two 2 4 (-1) .nil))))
    (.hubcap (.two 0 5 0 (.two 1 3 1 (.two 2 4 (-1) .nil)))))) (.split .hat 5 5 true false
    (.similar 0 0 true) (.split .hat 2 5 true true (.hubcap (.two 0 5 (-1) (.two 1 3 0 (.two 2 4 1
    .nil)))) (.split .hat 4 5 true false (.similar 0 0 true) (.split .fan1 0 5 true true (.split
    .fan1 5 5 true false (.hubcap (.two 0 5 (-2) (.two 1 3 1 (.two 2 4 1 .nil)))) (.hubcap (.two 0
    5 (-1) (.two 1 3 1 (.two 2 4 0 .nil))))) (.split .fan1 5 5 true false (.similar 0 0 true)
    (.hubcap (.two 0 5 0 (.two 1 3 0 (.two 2 4 0 .nil)))))))))))))

theorem hole22_ok :
    checkScript theRedpart theDruleFork [] c2holes goal22.1 goal22.2.1 goal22.2.2 hole22 =
      true := by
  decide +kernel

/-- Goal of hole 23 of the hub size 6 presentation. -/
def goal23 : ScriptGoal :=
  ([(.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))], (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))),
    (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 .nil)))))))

/-- Hole 23 of the hub size 6 presentation. -/
def hole23 : Script :=
  (.split .hat 1 6 false false (.similar 0 1 false) (.split .hat 2 6 false false (.similar 0 2
    false) (.split .hat 3 6 false false (.similar 0 3 false) (.split .hat 4 6 false false (.similar
    0 4 false) (.split .hat 5 6 false false (.similar 0 5 false) (.split .hat 0 5 true true
    (.hubcap (.two 0 5 2 (.two 1 3 (-1) (.two 2 4 (-1) .nil)))) (.split .hat 1 5 true false
    (.similar 0 1 false) (.split .hat 2 5 true false (.similar 0 2 false) (.split .hat 3 5 true
    false (.similar 0 3 false) (.split .hat 4 5 true false (.similar 0 4 false) (.split .hat 5 5
    true false (.similar 0 5 false) (.hubcap (.two 0 5 0 (.two 1 3 0 (.two 2 4 0
    .nil)))))))))))))))

theorem hole23_ok :
    checkScript theRedpart theDruleFork [] c2holes goal23.1 goal23.2.1 goal23.2.2 hole23 =
      true := by
  decide +kernel

/-- The goals of the holes of part 1. -/
def part1Holes : List ScriptGoal :=
  [goal0, goal1, goal2, goal3, goal4, goal5, goal6, goal7, goal8, goal9, goal10, goal11, goal12,
    goal13, goal14, goal15, goal16, goal17, goal18, goal19, goal20, goal21, goal22, goal23]

theorem part1Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part1Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole0_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole1_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole2_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole3_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole4_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole5_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole6_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole7_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole8_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole9_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole10_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole11_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole12_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole13_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole14_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole15_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole16_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole17_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole18_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole19_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole20_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole21_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole22_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole23_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present6
