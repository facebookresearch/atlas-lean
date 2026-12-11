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

public import MathlibExt.Combinatorics.FourColor.Present11Cuts

/-!
# Presentation for hub size 11, part 1

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present11.v`): subtrees of the presentation script for hub size 11, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present11

/-- Goal of hole 0 of the hub size 11 presentation. -/
def goal0 : ScriptGoal :=
  ([], (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))))

/-- Hole 0 of the hub size 11 presentation. -/
def hole0 : Script :=
  (.hubcapCut (.one 0 2 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 5 (.one 6 5 (.one 7 5 (.one
    8 5 (.one 9 5 (.one 10 4 .nil))))))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf,
    .leaf, .leaf, .leaf, .leaf])

theorem hole0_ok :
    checkScript theRedpart theDruleFork [] c2holes goal0.1 goal0.2.1 goal0.2.2 hole0 =
      true := by
  decide +kernel

/-- Goal of hole 1 of the hub size 11 presentation. -/
def goal1 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr57 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))))

/-- Hole 1 of the hub size 11 presentation. -/
def hole1 : Script :=
  (.similar 0 1 false)

theorem hole1_ok :
    checkScript theRedpart theDruleFork [] c2holes goal1.1 goal1.2.1 goal1.2.2 hole1 =
      true := by
  decide +kernel

/-- Goal of hole 2 of the hub size 11 presentation. -/
def goal2 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))))

/-- Hole 2 of the hub size 11 presentation. -/
def hole2 : Script :=
  (.similar 0 2 false)

theorem hole2_ok :
    checkScript theRedpart theDruleFork [] c2holes goal2.1 goal2.2.1 goal2.2.2 hole2 =
      true := by
  decide +kernel

/-- Goal of hole 3 of the hub size 11 presentation. -/
def goal3 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))))

/-- Hole 3 of the hub size 11 presentation. -/
def hole3 : Script :=
  (.similar 0 3 false)

theorem hole3_ok :
    checkScript theRedpart theDruleFork [] c2holes goal3.1 goal3.2.1 goal3.2.2 hole3 =
      true := by
  decide +kernel

/-- Goal of hole 4 of the hub size 11 presentation. -/
def goal4 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))))

/-- Hole 4 of the hub size 11 presentation. -/
def hole4 : Script :=
  (.similar 0 4 false)

theorem hole4_ok :
    checkScript theRedpart theDruleFork [] c2holes goal4.1 goal4.2.1 goal4.2.2 hole4 =
      true := by
  decide +kernel

/-- Goal of hole 5 of the hub size 11 presentation. -/
def goal5 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))))

/-- Hole 5 of the hub size 11 presentation. -/
def hole5 : Script :=
  (.similar 0 5 false)

theorem hole5_ok :
    checkScript theRedpart theDruleFork [] c2holes goal5.1 goal5.2.1 goal5.2.2 hole5 =
      true := by
  decide +kernel

/-- Goal of hole 6 of the hub size 11 presentation. -/
def goal6 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))))

/-- Hole 6 of the hub size 11 presentation. -/
def hole6 : Script :=
  (.similar 0 6 false)

theorem hole6_ok :
    checkScript theRedpart theDruleFork [] c2holes goal6.1 goal6.2.1 goal6.2.2 hole6 =
      true := by
  decide +kernel

/-- Goal of hole 7 of the hub size 11 presentation. -/
def goal7 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))))

/-- Hole 7 of the hub size 11 presentation. -/
def hole7 : Script :=
  (.similar 0 7 false)

theorem hole7_ok :
    checkScript theRedpart theDruleFork [] c2holes goal7.1 goal7.2.1 goal7.2.2 hole7 =
      true := by
  decide +kernel

/-- Goal of hole 8 of the hub size 11 presentation. -/
def goal8 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))))

/-- Hole 8 of the hub size 11 presentation. -/
def hole8 : Script :=
  (.similar 0 8 false)

theorem hole8_ok :
    checkScript theRedpart theDruleFork [] c2holes goal8.1 goal8.2.1 goal8.2.2 hole8 =
      true := by
  decide +kernel

/-- Goal of hole 9 of the hub size 11 presentation. -/
def goal9 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))))))))

/-- Hole 9 of the hub size 11 presentation. -/
def hole9 : Script :=
  (.similar 0 9 false)

theorem hole9_ok :
    checkScript theRedpart theDruleFork [] c2holes goal9.1 goal9.2.1 goal9.2.2 hole9 =
      true := by
  decide +kernel

/-- Goal of hole 10 of the hub size 11 presentation. -/
def goal10 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))))))), (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr89 .pr59
    .nil))))))))))))

/-- Hole 10 of the hub size 11 presentation. -/
def hole10 : Script :=
  (.similar 0 10 false)

theorem hole10_ok :
    checkScript theRedpart theDruleFork [] c2holes goal10.1 goal10.2.1 goal10.2.2 hole10 =
      true := by
  decide +kernel

/-- Goal of hole 11 of the hub size 11 presentation. -/
def goal11 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    .nil))))))))))))

/-- Hole 11 of the hub size 11 presentation. -/
def hole11 : Script :=
  (.hubcapCut (.one 0 4 (.one 1 3 (.one 2 4 (.one 3 5 (.one 4 5 (.one 5 5 (.one 6 5 (.one 7 5 (.one
    8 5 (.one 9 5 (.one 10 4 .nil))))))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf,
    .leaf, .leaf, .leaf, .leaf])

theorem hole11_ok :
    checkScript theRedpart theDruleFork [] c2holes goal11.1 goal11.2.1 goal11.2.2 hole11 =
      true := by
  decide +kernel

/-- Goal of hole 12 of the hub size 11 presentation. -/
def goal12 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    .nil))))))))))), (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr67 .pr59 .nil))))))))))))

/-- Hole 12 of the hub size 11 presentation. -/
def hole12 : Script :=
  (.similar 0 10 true)

theorem hole12_ok :
    checkScript theRedpart theDruleFork [] c2holes goal12.1 goal12.2.1 goal12.2.2 hole12 =
      true := by
  decide +kernel

/-- Goal of hole 13 of the hub size 11 presentation. -/
def goal13 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr55 .pr59 .nil))))))))))))

/-- Hole 13 of the hub size 11 presentation. -/
def hole13 : Script :=
  (.split .spoke 3 5 false false (.similar 0 2 false) (.hubcap (.one 0 4 (.one 1 2 (.one 2 4 (.one
    3 4 (.one 4 5 (.one 5 5 (.one 6 5 (.one 7 5 (.one 8 5 (.one 9 5 (.one 10 4 .nil)))))))))))))

theorem hole13_ok :
    checkScript theRedpart theDruleFork [] c2holes goal13.1 goal13.2.1 goal13.2.2 hole13 =
      true := by
  decide +kernel

/-- Goal of hole 14 of the hub size 11 presentation. -/
def goal14 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 .nil))))))))))))

/-- Hole 14 of the hub size 11 presentation. -/
def hole14 : Script :=
  (.similar 0 9 false)

theorem hole14_ok :
    checkScript theRedpart theDruleFork [] c2holes goal14.1 goal14.2.1 goal14.2.2 hole14 =
      true := by
  decide +kernel

/-- Goal of hole 15 of the hub size 11 presentation. -/
def goal15 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 .nil))))))))))))

/-- Hole 15 of the hub size 11 presentation. -/
def hole15 : Script :=
  (.split .spoke 2 5 false false (.similar 1 7 true) (.split .spoke 4 5 false false (.similar 1 3
    false) (.split .spoke 5 6 false false (.similar 0 3 false) (.hubcap (.one 0 4 (.one 1 4 (.one 2
    4 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 5 (.one 7 5 (.one 8 5 (.one 9 5 (.one 10 4
    .nil)))))))))))))))

theorem hole15_ok :
    checkScript theRedpart theDruleFork [] c2holes goal15.1 goal15.2.1 goal15.2.2 hole15 =
      true := by
  decide +kernel

/-- Goal of hole 16 of the hub size 11 presentation. -/
def goal16 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))),
    (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr77 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 .nil))))))))))))

/-- Hole 16 of the hub size 11 presentation. -/
def hole16 : Script :=
  (.similar 0 8 false)

theorem hole16_ok :
    checkScript theRedpart theDruleFork [] c2holes goal16.1 goal16.2.1 goal16.2.2 hole16 =
      true := by
  decide +kernel

/-- Goal of hole 17 of the hub size 11 presentation. -/
def goal17 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))),
    (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr77 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 .nil))))))))))))

/-- Hole 17 of the hub size 11 presentation. -/
def hole17 : Script :=
  (.split .spoke 3 5 false false (.similar 2 6 true) (.split .spoke 5 5 false false (.similar 2 4
    false) (.split .spoke 6 6 false false (.similar 1 4 false) (.split .spoke 7 6 false false
    (.similar 0 4 false) (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 5 4 (.one
    6 5 (.one 7 5 (.one 8 5 (.one 9 5 (.one 10 4 .nil))))))))))))))))

theorem hole17_ok :
    checkScript theRedpart theDruleFork [] c2holes goal17.1 goal17.2.1 goal17.2.2 hole17 =
      true := by
  decide +kernel

/-- Goal of hole 18 of the hub size 11 presentation. -/
def goal18 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr77 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 .nil))))))))))))

/-- Hole 18 of the hub size 11 presentation. -/
def hole18 : Script :=
  (.similar 0 7 false)

theorem hole18_ok :
    checkScript theRedpart theDruleFork [] c2holes goal18.1 goal18.2.1 goal18.2.2 hole18 =
      true := by
  decide +kernel

/-- Goal of hole 19 of the hub size 11 presentation. -/
def goal19 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr57 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 .nil))))))))))))

/-- Hole 19 of the hub size 11 presentation. -/
def hole19 : Script :=
  (.split .spoke 4 5 false false (.similar 3 5 true) (.split .spoke 6 5 false false (.similar 3 5
    false) (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 5
    (.one 8 5 (.one 9 5 (.one 10 4 .nil))))))))))))))

theorem hole19_ok :
    checkScript theRedpart theDruleFork [] c2holes goal19.1 goal19.2.1 goal19.2.2 hole19 =
      true := by
  decide +kernel

/-- Goal of hole 20 of the hub size 11 presentation. -/
def goal20 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))),
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr77 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    .nil))))))))))))

/-- Hole 20 of the hub size 11 presentation. -/
def hole20 : Script :=
  (.similar 0 6 false)

theorem hole20_ok :
    checkScript theRedpart theDruleFork [] c2holes goal20.1 goal20.2.1 goal20.2.2 hole20 =
      true := by
  decide +kernel

/-- Goal of hole 21 of the hub size 11 presentation. -/
def goal21 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))),
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    .nil))))))))))))

/-- Hole 21 of the hub size 11 presentation. -/
def hole21 : Script :=
  (.hubcap (.one 0 4 (.one 1 3 (.one 2 5 (.one 5 5 (.one 6 5 (.one 7 5 (.one 8 5 (.one 9 5 (.one 10
    4 (.two 3 4 9 .nil)))))))))))

theorem hole21_ok :
    checkScript theRedpart theDruleFork [] c2holes goal21.1 goal21.2.1 goal21.2.2 hole21 =
      true := by
  decide +kernel

/-- Goal of hole 22 of the hub size 11 presentation. -/
def goal22 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))),
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    .nil))))))))))))

/-- Hole 22 of the hub size 11 presentation. -/
def hole22 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 5 (.one 6 5 (.one 7 5 (.one 8 5 (.one 9 5 (.one 10
    4 (.two 4 5 9 .nil)))))))))))

theorem hole22_ok :
    checkScript theRedpart theDruleFork [] c2holes goal22.1 goal22.2.1 goal22.2.2 hole22 =
      true := by
  decide +kernel

/-- Goal of hole 23 of the hub size 11 presentation. -/
def goal23 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))),
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    .nil))))))))))))

/-- Hole 23 of the hub size 11 presentation. -/
def hole23 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 5 (.one 7 5 (.one 8 5 (.one 9 5 (.one 10
    4 (.two 5 6 9 .nil)))))))))))

theorem hole23_ok :
    checkScript theRedpart theDruleFork [] c2holes goal23.1 goal23.2.1 goal23.2.2 hole23 =
      true := by
  decide +kernel

/-- Goal of hole 24 of the hub size 11 presentation. -/
def goal24 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))),
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    .nil))))))))))))

/-- Hole 24 of the hub size 11 presentation. -/
def hole24 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 4 (.one 5 5 (.one 8 5 (.one 9 5 (.one 10
    4 (.two 6 7 9 .nil)))))))))))

theorem hole24_ok :
    checkScript theRedpart theDruleFork [] c2holes goal24.1 goal24.2.1 goal24.2.2 hole24 =
      true := by
  decide +kernel

/-- Goal of hole 25 of the hub size 11 presentation. -/
def goal25 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))),
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    .nil))))))))))))

/-- Hole 25 of the hub size 11 presentation. -/
def hole25 : Script :=
  (.split .spoke 6 5 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5
    4 (.one 6 5 (.one 9 5 (.one 10 4 (.two 7 8 9 .nil))))))))))) (.hubcap (.one 0 4 (.one 1 4 (.one
    2 5 (.one 3 5 (.one 4 5 (.one 5 5 (.one 10 4 (.two 6 7 9 (.two 8 9 9 .nil)))))))))))

theorem hole25_ok :
    checkScript theRedpart theDruleFork [] c2holes goal25.1 goal25.2.1 goal25.2.2 hole25 =
      true := by
  decide +kernel

/-- Goal of hole 26 of the hub size 11 presentation. -/
def goal26 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 .nil))))))))))))

/-- Hole 26 of the hub size 11 presentation. -/
def hole26 : Script :=
  (.similar 0 1 false)

theorem hole26_ok :
    checkScript theRedpart theDruleFork [] c2holes goal26.1 goal26.2.1 goal26.2.2 hole26 =
      true := by
  decide +kernel

/-- Goal of hole 27 of the hub size 11 presentation. -/
def goal27 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 .nil))))))))))))

/-- Hole 27 of the hub size 11 presentation. -/
def hole27 : Script :=
  (.similar 0 2 false)

theorem hole27_ok :
    checkScript theRedpart theDruleFork [] c2holes goal27.1 goal27.2.1 goal27.2.2 hole27 =
      true := by
  decide +kernel

/-- Goal of hole 28 of the hub size 11 presentation. -/
def goal28 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr77 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 .nil))))))))))))

/-- Hole 28 of the hub size 11 presentation. -/
def hole28 : Script :=
  (.similar 0 3 false)

theorem hole28_ok :
    checkScript theRedpart theDruleFork [] c2holes goal28.1 goal28.2.1 goal28.2.2 hole28 =
      true := by
  decide +kernel

/-- Goal of hole 29 of the hub size 11 presentation. -/
def goal29 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr77 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 .nil))))))))))))

/-- Hole 29 of the hub size 11 presentation. -/
def hole29 : Script :=
  (.similar 0 4 false)

theorem hole29_ok :
    checkScript theRedpart theDruleFork [] c2holes goal29.1 goal29.2.1 goal29.2.2 hole29 =
      true := by
  decide +kernel

/-- Goal of hole 30 of the hub size 11 presentation. -/
def goal30 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 .nil))))))))))))

/-- Hole 30 of the hub size 11 presentation. -/
def hole30 : Script :=
  (.similar 0 5 false)

theorem hole30_ok :
    checkScript theRedpart theDruleFork [] c2holes goal30.1 goal30.2.1 goal30.2.2 hole30 =
      true := by
  decide +kernel

/-- Goal of hole 31 of the hub size 11 presentation. -/
def goal31 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr57 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 .nil))))))))))))

/-- Hole 31 of the hub size 11 presentation. -/
def hole31 : Script :=
  (.similar 0 6 false)

theorem hole31_ok :
    checkScript theRedpart theDruleFork [] c2holes goal31.1 goal31.2.1 goal31.2.2 hole31 =
      true := by
  decide +kernel

/-- Goal of hole 32 of the hub size 11 presentation. -/
def goal32 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr57 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 .nil))))))))))))

/-- Hole 32 of the hub size 11 presentation. -/
def hole32 : Script :=
  (.similar 0 7 false)

theorem hole32_ok :
    checkScript theRedpart theDruleFork [] c2holes goal32.1 goal32.2.1 goal32.2.2 hole32 =
      true := by
  decide +kernel

/-- Goal of hole 33 of the hub size 11 presentation. -/
def goal33 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr77 .pr59
    (.cons .pr57 .pr59 (.cons .pr57 .pr59 .nil))))))))))))

/-- Hole 33 of the hub size 11 presentation. -/
def hole33 : Script :=
  (.similar 0 8 false)

theorem hole33_ok :
    checkScript theRedpart theDruleFork [] c2holes goal33.1 goal33.2.1 goal33.2.2 hole33 =
      true := by
  decide +kernel

/-- Goal of hole 34 of the hub size 11 presentation. -/
def goal34 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr77 .pr59 (.cons .pr57 .pr59 .nil))))))))))))

/-- Hole 34 of the hub size 11 presentation. -/
def hole34 : Script :=
  (.similar 0 9 false)

theorem hole34_ok :
    checkScript theRedpart theDruleFork [] c2holes goal34.1 goal34.2.1 goal34.2.2 hole34 =
      true := by
  decide +kernel

/-- Goal of hole 35 of the hub size 11 presentation. -/
def goal35 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    .nil))))))))))), (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr59 .nil))))))))))))

/-- Hole 35 of the hub size 11 presentation. -/
def hole35 : Script :=
  (.similar 0 10 false)

theorem hole35_ok :
    checkScript theRedpart theDruleFork [] c2holes goal35.1 goal35.2.1 goal35.2.2 hole35 =
      true := by
  decide +kernel

/-- Goal of hole 36 of the hub size 11 presentation. -/
def goal36 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 .nil))))))))))))

/-- Hole 36 of the hub size 11 presentation. -/
def hole36 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 4 (.one 4 5 (.one 5 5 (.one 6 5 (.one 7 5 (.one 8
    5 (.one 9 5 (.one 10 4 .nil))))))))))))

theorem hole36_ok :
    checkScript theRedpart theDruleFork [] c2holes goal36.1 goal36.2.1 goal36.2.2 hole36 =
      true := by
  decide +kernel

/-- Goal of hole 37 of the hub size 11 presentation. -/
def goal37 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 .nil))))))))))))

/-- Hole 37 of the hub size 11 presentation. -/
def hole37 : Script :=
  (.hubcap (.one 2 4 (.one 3 5 (.one 6 5 (.one 7 5 (.one 8 5 (.one 9 5 (.one 10 4 (.two 0 1 8 (.two
    4 5 9 .nil))))))))))

theorem hole37_ok :
    checkScript theRedpart theDruleFork [] c2holes goal37.1 goal37.2.1 goal37.2.2 hole37 =
      true := by
  decide +kernel

/-- Goal of hole 38 of the hub size 11 presentation. -/
def goal38 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 .nil))))))))))))

/-- Hole 38 of the hub size 11 presentation. -/
def hole38 : Script :=
  (.hubcap (.one 2 4 (.one 3 4 (.one 4 5 (.one 5 5 (.one 6 5 (.one 7 5 (.one 8 5 (.one 9 5 (.one 10
    4 (.two 0 1 8 .nil)))))))))))

theorem hole38_ok :
    checkScript theRedpart theDruleFork [] c2holes goal38.1 goal38.2.1 goal38.2.2 hole38 =
      true := by
  decide +kernel

/-- Goal of hole 39 of the hub size 11 presentation. -/
def goal39 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 .nil))))))))))))

/-- Hole 39 of the hub size 11 presentation. -/
def hole39 : Script :=
  (.hubcap (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 5 (.one 7 5 (.one 8 5 (.one 9 5 (.one 10
    4 (.two 0 1 8 .nil)))))))))))

theorem hole39_ok :
    checkScript theRedpart theDruleFork [] c2holes goal39.1 goal39.2.1 goal39.2.2 hole39 =
      true := by
  decide +kernel

/-- Goal of hole 40 of the hub size 11 presentation. -/
def goal40 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 .nil))))))))))))

/-- Hole 40 of the hub size 11 presentation. -/
def hole40 : Script :=
  (.hubcap (.one 2 4 (.one 3 5 (.one 4 5 (.one 5 5 (.one 6 5 (.one 9 5 (.one 10 4 (.two 0 1 8 (.two
    7 8 9 .nil))))))))))

theorem hole40_ok :
    checkScript theRedpart theDruleFork [] c2holes goal40.1 goal40.2.1 goal40.2.2 hole40 =
      true := by
  decide +kernel

/-- Goal of hole 41 of the hub size 11 presentation. -/
def goal41 : ScriptGoal :=
  ([(.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))))))], (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 .nil))))))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr59 .nil))))))))))))

/-- Hole 41 of the hub size 11 presentation. -/
def hole41 : Script :=
  (.similar 0 10 false)

theorem hole41_ok :
    checkScript theRedpart theDruleFork [] c2holes goal41.1 goal41.2.1 goal41.2.2 hole41 =
      true := by
  decide +kernel

/-- Goal of hole 42 of the hub size 11 presentation. -/
def goal42 : ScriptGoal :=
  ([(.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))))))], (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 .nil))))))))))))

/-- Hole 42 of the hub size 11 presentation. -/
def hole42 : Script :=
  (.split .spoke 7 5 true false (.split .spoke 8 5 true false .reducible (.split .spoke 9 5 false
    false (.similar 0 8 false) (.split .hat 1 6 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 5
    (.one 3 5 (.one 4 5 (.one 5 5 (.one 6 5 (.one 7 4 (.one 8 5 (.one 9 4 (.one 10 4
    .nil)))))))))))) (.split .fan1 0 5 true false .reducible (.split .hat 8 6 false false (.hubcap
    (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 5 (.one 6 5 (.one 7 4 (.one 8 4 (.one
    9 4 (.one 10 4 .nil)))))))))))) (.split .fan1 8 5 true false .reducible (.split .hat 9 6 false
    false (.hubcap (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 5 (.one 6 5 (.one 7 4
    (.one 8 4 (.one 9 4 (.one 10 4 .nil)))))))))))) (.split .fan1 8 6 true false .reducible (.split
    .hat 0 6 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 5 (.one
    6 5 (.one 7 4 (.one 8 5 (.one 9 4 (.one 10 4 .nil)))))))))))) (.split .fan1 0 6 true false
    .reducible (.split .hat 1 5 false true (.split .hat 2 5 false false (.hubcap (.one 0 5 (.one 1
    3 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 5 (.one 6 5 (.one 7 4 (.one 8 5 (.one 9 4 (.one 10 4
    .nil)))))))))))) (.split .hat 3 6 true false .reducible (.split .hat 10 5 true false .reducible
    (.split .hat 4 5 false false (.hubcap (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 5 (.one 5
    5 (.one 6 5 (.one 7 4 (.one 8 5 (.one 9 4 (.one 10 4 .nil)))))))))))) (.hubcap (.one 0 5 (.one
    1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 6 5 (.one 7 4 (.one 9 4 (.one 10 4 (.two 5 8 9
    .nil))))))))))))))) (.split .hat 8 5 false false (.similar 0 2 true) (.split .hat 2 6 true
    false .reducible (.split .hat 7 6 true false .reducible (.split .hat 3 5 false false (.hubcap
    (.one 0 5 (.one 1 4 (.one 2 4 (.one 3 5 (.one 4 5 (.one 5 5 (.one 6 5 (.one 7 4 (.one 8 5 (.one
    9 4 (.one 10 4 .nil)))))))))))) (.hubcap (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 5 (.one 5 5
    (.one 7 4 (.one 8 5 (.one 9 4 (.one 10 4 (.two 4 6 9 .nil)))))))))))))))))))))))))) (.split
    .spoke 8 5 false false (.similar 0 7 false) (.split .spoke 9 5 false false (.hubcap (.one 0 5
    (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 5 (.one 6 4 (.one 7 5 (.one 9 5 (.two 8 10 7
    .nil))))))))))) (.split .hat 1 6 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 5
    (.one 4 5 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.one 9 5 (.one 10 4 .nil)))))))))))) (.split
    .fan1 0 5 true false .reducible (.split .hat 7 6 false false (.hubcap (.one 0 5 (.one 1 4 (.one
    2 5 (.one 3 5 (.one 4 5 (.one 5 5 (.one 6 4 (.one 7 4 (.one 8 4 (.one 9 5 (.one 10 4
    .nil)))))))))))) (.split .fan1 7 5 true false .reducible (.split .hat 8 6 false false (.hubcap
    (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 5 (.one 6 4 (.one 7 4 (.one 8 4 (.one
    9 5 (.one 10 4 .nil)))))))))))) (.split .fan1 7 6 true false .reducible (.split .hat 0 6 false
    false (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 5 (.one 6 4 (.one 7 5
    (.one 8 4 (.one 9 5 (.one 10 4 .nil)))))))))))) (.split .fan1 0 6 true false .reducible (.split
    .hat 1 5 false true (.split .hat 2 5 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 5 (.one 3
    5 (.one 4 5 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.one 9 5 (.one 10 4 .nil))))))))))))
    (.split .hat 3 6 true false .reducible (.split .hat 10 5 true false .reducible (.split .hat 4 5
    false false (.hubcap (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 5 (.one 5 5 (.one 6 4
    (.one 7 5 (.one 8 4 (.one 9 5 (.one 10 4 .nil)))))))))))) (.hubcap (.one 0 5 (.one 1 4 (.one 2
    5 (.one 3 5 (.one 4 5 (.one 6 4 (.one 7 5 (.one 8 4 (.one 10 4 (.two 5 9 9 .nil)))))))))))))))
    (.split .hat 7 5 false false (.similar 0 3 true) (.split .hat 2 6 true false .reducible (.split
    .hat 6 6 true false .reducible (.hubcap (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 5 (.one
    6 4 (.one 8 4 (.one 9 5 (.one 10 4 (.two 0 7 9 .nil))))))))))))))))))))))))))

theorem hole42_ok :
    checkScript theRedpart theDruleFork [] c2holes goal42.1 goal42.2.1 goal42.2.2 hole42 =
      true := by
  decide +kernel

/-- Goal of hole 43 of the hub size 11 presentation. -/
def goal43 : ScriptGoal :=
  ([(.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))))))], (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 .nil))))))))))))

/-- Hole 43 of the hub size 11 presentation. -/
def hole43 : Script :=
  (.split .spoke 7 5 false false (.similar 0 6 false) (.split .spoke 8 5 false false (.hubcap (.one
    0 5 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 5 (.one 9 4
    (.one 10 4 .nil)))))))))))) (.split .spoke 9 5 false false (.hubcap (.one 0 5 (.one 1 4 (.one 2
    5 (.one 3 5 (.one 4 5 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 4 (.one 9 5 (.one 10 4
    .nil)))))))))))) (.split .hat 1 6 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 5
    (.one 4 5 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 5 (.one 9 5 (.one 10 4 .nil)))))))))))) (.split
    .fan1 0 5 true false .reducible (.split .hat 6 6 false false (.hubcap (.one 0 5 (.one 1 4 (.one
    2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 5 (.one 9 5 (.one 10 4
    .nil)))))))))))) (.split .fan1 6 5 true false .reducible (.split .hat 7 6 false false (.hubcap
    (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 5 (.one
    9 5 (.one 10 4 .nil)))))))))))) (.split .fan1 6 6 true false .reducible (.split .hat 0 6 false
    false (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.one 6 5 (.one 7 4
    (.one 8 5 (.one 9 5 (.one 10 4 .nil)))))))))))) (.split .fan1 0 6 true false .reducible (.split
    .hat 1 5 false true (.split .hat 2 5 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 5 (.one 3
    5 (.one 4 5 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 5 (.one 9 5 (.one 10 4 .nil))))))))))))
    (.split .hat 3 6 true false .reducible (.split .hat 10 5 true false .reducible (.split .hat 4 5
    false false (.hubcap (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 5 (.one 5 4 (.one 6 5
    (.one 7 4 (.one 8 5 (.one 9 5 (.one 10 4 .nil)))))))))))) (.hubcap (.one 0 5 (.one 1 4 (.one 2
    5 (.one 3 5 (.one 4 5 (.one 5 4 (.one 7 4 (.one 8 5 (.one 10 4 (.two 6 9 9 .nil)))))))))))))))
    (.split .hat 6 5 false false (.similar 0 4 true) (.split .hat 2 6 true false .reducible (.split
    .hat 5 6 true false .reducible (.hubcap (.one 0 5 (.one 1 4 (.one 3 5 (.one 5 4 (.one 6 5 (.one
    7 4 (.one 8 5 (.one 9 5 (.one 10 4 (.two 2 4 9 .nil))))))))))))))))))))))))))

theorem hole43_ok :
    checkScript theRedpart theDruleFork [] c2holes goal43.1 goal43.2.1 goal43.2.2 hole43 =
      true := by
  decide +kernel

/-- Goal of hole 44 of the hub size 11 presentation. -/
def goal44 : ScriptGoal :=
  ([(.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 .nil))))))))))))

/-- Hole 44 of the hub size 11 presentation. -/
def hole44 : Script :=
  (.split .spoke 6 5 false false (.similar 1 5 false) (.split .spoke 7 5 false false (.hubcap (.one
    0 5 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 5 (.one 10 4 (.two 8 9
    9 .nil))))))))))) (.split .spoke 8 5 false false (.hubcap (.one 0 5 (.one 1 4 (.one 2 5 (.one 3
    5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.one 8 5 (.one 9 4 (.one 10 4 .nil))))))))))))
    (.split .spoke 9 5 true false (.similar 0 5 false) (.hubcap (.one 0 5 (.one 1 4 (.one 2 5 (.one
    3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.one 9 5 (.one 10 4 .nil))))))))))))))))

theorem hole44_ok :
    checkScript theRedpart theDruleFork [] c2holes goal44.1 goal44.2.1 goal44.2.2 hole44 =
      true := by
  decide +kernel

/-- Goal of hole 45 of the hub size 11 presentation. -/
def goal45 : ScriptGoal :=
  ([(.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 .nil))))))))))))

/-- Hole 45 of the hub size 11 presentation. -/
def hole45 : Script :=
  (.split .spoke 5 5 false false (.similar 1 4 false) (.split .spoke 6 5 true true (.split .spoke 7
    5 true true (.split .spoke 8 5 true false (.similar 0 4 false) (.split .spoke 9 5 false false
    (.similar 1 8 false) (.hubcap (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 5 (.one 5 4 (.one
    6 5 (.one 7 4 (.one 8 5 (.one 9 4 (.one 10 4 .nil)))))))))))))) (.split .spoke 8 5 false false
    (.similar 2 7 false) (.split .spoke 9 5 true false (.similar 0 7 false) (.hubcap (.one 0 5
    (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 5 (.one 5 4 (.one 6 4 (.one 7 5 (.one 8 4 (.one 9 5 (.one
    10 4 .nil))))))))))))))) (.split .spoke 7 5 false false (.similar 2 6 false) (.split .spoke 9 5
    true false (.similar 0 6 true) (.split .spoke 8 5 false false (.similar 2 8 false) (.hubcap
    (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 5 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 4 (.one
    9 5 (.one 10 4 .nil)))))))))))))))))

theorem hole45_ok :
    checkScript theRedpart theDruleFork [] c2holes goal45.1 goal45.2.1 goal45.2.2 hole45 =
      true := by
  decide +kernel

/-- Goal of hole 46 of the hub size 11 presentation. -/
def goal46 : ScriptGoal :=
  ([(.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 .nil))))))))))))

/-- Hole 46 of the hub size 11 presentation. -/
def hole46 : Script :=
  (.split .spoke 4 5 false false (.similar 1 3 false) (.split .spoke 5 5 true true (.split .spoke 6
    5 true false (.similar 0 3 false) (.split .spoke 7 5 false false (.similar 1 6 false) (.hubcap
    (.one 0 5 (.one 1 4 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 5 (.one
    9 5 (.one 10 4 .nil)))))))))))))) (.split .spoke 6 5 false false (.similar 2 5 false) (.split
    .spoke 7 5 true false (.similar 0 5 false) (.split .spoke 8 5 false false (.similar 2 7 false)
    (.split .spoke 9 5 true false (.similar 1 7 false) (.hubcap (.one 0 5 (.one 1 4 (.one 2 4 (.one
    3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.one 9 5 (.one 10 4
    .nil))))))))))))))))))

theorem hole46_ok :
    checkScript theRedpart theDruleFork [] c2holes goal46.1 goal46.2.1 goal46.2.2 hole46 =
      true := by
  decide +kernel

/-- Goal of hole 47 of the hub size 11 presentation. -/
def goal47 : ScriptGoal :=
  ([(.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))))))], (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 .nil))))))))))))

/-- Part of a presentation script. -/
def hole47_0 : Script :=
  (.split .hat 0 5 false false (.similar 0 6 false) (.split .fan1 0 5 false false (.similar 0 6
    false) (.split .fan1 2 5 false false (.similar 0 6 false) (.split .fan1 4 5 false false
    (.similar 0 6 false) (.split .fan1 6 5 false false (.similar 0 6 false) .reducible)))))

/-- Hole 47 of the hub size 11 presentation. -/
def hole47 : Script :=
  (.split .spoke 3 5 false false (.similar 1 2 false) (.split .spoke 4 5 true false (.similar 0 2
    false) (.split .spoke 5 5 false false (.similar 1 4 false) (.split .spoke 6 5 true false
    (.similar 0 4 false) (.split .spoke 7 5 false false (.similar 1 6 false) (.split .spoke 8 5
    false false (.similar 0 8 false) (.split .spoke 9 5 false false (.similar 0 6 false) (.split
    .hat 1 5 false false (.similar 0 6 false) (.split .hat 2 5 false false (.similar 0 6 false)
    (.split .hat 3 5 false false (.similar 0 6 false) (.split .hat 4 5 false false (.similar 0 6
    false) (.split .hat 5 5 false false (.similar 0 6 false) (.split .hat 6 5 false false (.similar
    0 6 false) (.split .hat 7 5 false false (.similar 0 6 false) (.split .hat 8 5 false false
    (.similar 0 6 false) (.split .hat 9 5 false false (.similar 0 6 false) (.split .hat 10 5 false
    false (.similar 0 6 false) hole47_0)))))))))))))))))

theorem hole47_ok :
    checkScript theRedpart theDruleFork [] c2holes goal47.1 goal47.2.1 goal47.2.2 hole47 =
      true := by
  decide +kernel

/-- Goal of hole 48 of the hub size 11 presentation. -/
def goal48 : ScriptGoal :=
  ([(.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 .nil))))))))))))

/-- Hole 48 of the hub size 11 presentation. -/
def hole48 : Script :=
  (.split .spoke 1 5 false false (.similar 0 1 false) (.split .spoke 2 5 false false (.similar 0 2
    false) (.split .spoke 3 5 false false (.similar 0 3 false) (.split .spoke 4 5 false false
    (.similar 0 4 false) (.split .spoke 5 5 false false (.similar 0 5 false) (.split .spoke 6 5
    false false (.similar 0 6 false) (.split .spoke 7 5 false false (.similar 0 7 false) (.split
    .spoke 8 5 false false (.similar 0 8 false) (.split .spoke 9 5 false false (.similar 0 9 false)
    (.split .spoke 10 5 false false (.similar 0 10 false) .reducible))))))))))

theorem hole48_ok :
    checkScript theRedpart theDruleFork [] c2holes goal48.1 goal48.2.1 goal48.2.2 hole48 =
      true := by
  decide +kernel

/-- The goals of the holes of part 1. -/
def part1Holes : List ScriptGoal :=
  [goal0, goal1, goal2, goal3, goal4, goal5, goal6, goal7, goal8, goal9, goal10, goal11, goal12,
    goal13, goal14, goal15, goal16, goal17, goal18, goal19, goal20, goal21, goal22, goal23, goal24,
    goal25, goal26, goal27, goal28, goal29, goal30, goal31, goal32, goal33, goal34, goal35, goal36,
    goal37, goal38, goal39, goal40, goal41, goal42, goal43, goal44, goal45, goal46, goal47, goal48]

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
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole24_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole25_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole26_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole27_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole28_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole29_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole30_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole31_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole32_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole33_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole34_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole35_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole36_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole37_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole38_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole39_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole40_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole41_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole42_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole43_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole44_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole45_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole46_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole47_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole48_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present11
