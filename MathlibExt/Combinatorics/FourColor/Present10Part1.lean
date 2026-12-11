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

public import MathlibExt.Combinatorics.FourColor.Present10Cuts

/-!
# Presentation for hub size 10, part 1

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present10.v`): subtrees of the presentation script for hub size 10, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present10

/-- Goal of hole 0 of the hub size 10 presentation. -/
def goal0 : ScriptGoal :=
  ([], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69
    .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69
    .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69
    .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 0 of the hub size 10 presentation. -/
def hole0 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 4 (.one 9 4 (.two 7
    8 6 .nil))))))))))

theorem hole0_ok :
    checkScript theRedpart theDruleFork [] c2holes goal0.1 goal0.2.1 goal0.2.2 hole0 =
      true := by
  decide +kernel

/-- Goal of hole 1 of the hub size 10 presentation. -/
def goal1 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 1 of the hub size 10 presentation. -/
def hole1 : Script :=
  (.similar 0 1 false)

theorem hole1_ok :
    checkScript theRedpart theDruleFork [] c2holes goal1.1 goal1.2.1 goal1.2.2 hole1 =
      true := by
  decide +kernel

/-- Goal of hole 2 of the hub size 10 presentation. -/
def goal2 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 2 of the hub size 10 presentation. -/
def hole2 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.two 8
    9 7 .nil))))))))))

theorem hole2_ok :
    checkScript theRedpart theDruleFork [] c2holes goal2.1 goal2.2.1 goal2.2.2 hole2 =
      true := by
  decide +kernel

/-- Goal of hole 3 of the hub size 10 presentation. -/
def goal3 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 3 of the hub size 10 presentation. -/
def hole3 : Script :=
  (.split .spoke 1 5 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5
    4 (.one 6 4 (.one 9 4 (.two 7 8 6 .nil)))))))))) (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3
    5 (.one 4 4 (.one 5 4 (.one 6 4 (.one 9 4 (.two 7 8 6 .nil)))))))))))

theorem hole3_ok :
    checkScript theRedpart theDruleFork [] c2holes goal3.1 goal3.2.1 goal3.2.2 hole3 =
      true := by
  decide +kernel

/-- Goal of hole 4 of the hub size 10 presentation. -/
def goal4 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 4 of the hub size 10 presentation. -/
def hole4 : Script :=
  (.split .spoke 1 5 false false (.similar 0 5 true) (.split .spoke 2 5 false false (.hubcap (.one
    0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.two 8 9 7
    .nil)))))))))) (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 4 (.one 5 4 (.two 6 7 6
    (.two 8 9 7 .nil)))))))))))

theorem hole4_ok :
    checkScript theRedpart theDruleFork [] c2holes goal4.1 goal4.2.1 goal4.2.2 hole4 =
      true := by
  decide +kernel

/-- Goal of hole 5 of the hub size 10 presentation. -/
def goal5 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 5 of the hub size 10 presentation. -/
def hole5 : Script :=
  (.similar 0 1 false)

theorem hole5_ok :
    checkScript theRedpart theDruleFork [] c2holes goal5.1 goal5.2.1 goal5.2.2 hole5 =
      true := by
  decide +kernel

/-- Goal of hole 6 of the hub size 10 presentation. -/
def goal6 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 6 of the hub size 10 presentation. -/
def hole6 : Script :=
  (.split .spoke 2 5 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 4 (.one 4 4 (.one 5
    4 (.one 6 4 (.one 7 4 (.one 8 4 (.one 9 4 .nil))))))))))) (.split .spoke 1 5 false false
    (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.two
    8 9 7 .nil)))))))))) (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 4 (.one
    6 4 (.one 9 4 (.two 7 8 6 .nil))))))))))))

theorem hole6_ok :
    checkScript theRedpart theDruleFork [] c2holes goal6.1 goal6.2.1 goal6.2.2 hole6 =
      true := by
  decide +kernel

/-- Goal of hole 7 of the hub size 10 presentation. -/
def goal7 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 7 of the hub size 10 presentation. -/
def hole7 : Script :=
  (.split .spoke 1 5 false false (.similar 0 4 true) (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3
    4 (.one 4 5 (.one 5 4 (.one 6 4 (.one 9 4 (.two 7 8 6 .nil)))))))))))

theorem hole7_ok :
    checkScript theRedpart theDruleFork [] c2holes goal7.1 goal7.2.1 goal7.2.2 hole7 =
      true := by
  decide +kernel

/-- Goal of hole 8 of the hub size 10 presentation. -/
def goal8 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 8 of the hub size 10 presentation. -/
def hole8 : Script :=
  (.split .spoke 1 5 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 4 (.one 4 5 (.one 5
    4 (.one 6 4 (.one 9 4 (.two 7 8 6 .nil)))))))))) (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3
    4 (.one 4 5 (.one 5 3 (.one 6 4 (.one 9 4 (.two 7 8 6 .nil)))))))))))

theorem hole8_ok :
    checkScript theRedpart theDruleFork [] c2holes goal8.1 goal8.2.1 goal8.2.2 hole8 =
      true := by
  decide +kernel

/-- Goal of hole 9 of the hub size 10 presentation. -/
def goal9 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 9 of the hub size 10 presentation. -/
def hole9 : Script :=
  (.similar 0 4 true)

theorem hole9_ok :
    checkScript theRedpart theDruleFork [] c2holes goal9.1 goal9.2.1 goal9.2.2 hole9 =
      true := by
  decide +kernel

/-- Goal of hole 10 of the hub size 10 presentation. -/
def goal10 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 10 of the hub size 10 presentation. -/
def hole10 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 4 4 (.one 5 4 (.one 6 4 (.one 9 4 (.two 2 3 9 (.two 7 8 6
    .nil)))))))))

theorem hole10_ok :
    checkScript theRedpart theDruleFork [] c2holes goal10.1 goal10.2.1 goal10.2.2 hole10 =
      true := by
  decide +kernel

/-- Goal of hole 11 of the hub size 10 presentation. -/
def goal11 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 11 of the hub size 10 presentation. -/
def hole11 : Script :=
  (.similar 0 4 true)

theorem hole11_ok :
    checkScript theRedpart theDruleFork [] c2holes goal11.1 goal11.2.1 goal11.2.2 hole11 =
      true := by
  decide +kernel

/-- Goal of hole 12 of the hub size 10 presentation. -/
def goal12 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 12 of the hub size 10 presentation. -/
def hole12 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.two 6 7 5 (.two 8 9 7
    .nil)))))))))

theorem hole12_ok :
    checkScript theRedpart theDruleFork [] c2holes goal12.1 goal12.2.1 goal12.2.2 hole12 =
      true := by
  decide +kernel

/-- Goal of hole 13 of the hub size 10 presentation. -/
def goal13 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 13 of the hub size 10 presentation. -/
def hole13 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.one 6 3 (.one 7 4 (.two 8
    9 5 .nil))))))))))

theorem hole13_ok :
    checkScript theRedpart theDruleFork [] c2holes goal13.1 goal13.2.1 goal13.2.2 hole13 =
      true := by
  decide +kernel

/-- Goal of hole 14 of the hub size 10 presentation. -/
def goal14 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 14 of the hub size 10 presentation. -/
def hole14 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.one 6 4 (.one 7 2 (.two 8
    9 6 .nil))))))))))

theorem hole14_ok :
    checkScript theRedpart theDruleFork [] c2holes goal14.1 goal14.2.1 goal14.2.2 hole14 =
      true := by
  decide +kernel

/-- Goal of hole 15 of the hub size 10 presentation. -/
def goal15 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 .nil)))))))))))

/-- Hole 15 of the hub size 10 presentation. -/
def hole15 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.two 6 7 7 (.two 8 9 5
    .nil)))))))))

theorem hole15_ok :
    checkScript theRedpart theDruleFork [] c2holes goal15.1 goal15.2.1 goal15.2.2 hole15 =
      true := by
  decide +kernel

/-- Goal of hole 16 of the hub size 10 presentation. -/
def goal16 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil)))))))))))

/-- Hole 16 of the hub size 10 presentation. -/
def hole16 : Script :=
  (.split .hat 6 6 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4
    (.two 6 7 5 (.two 8 9 7 .nil))))))))) (.split .fan1 6 5 true false .reducible (.split .hat 7 6
    false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.one 6 3
    (.one 7 2 (.two 8 9 7 .nil)))))))))) (.split .hat 8 6 false false (.hubcap (.one 0 4 (.one 1 5
    (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.one 6 4 (.one 7 2 (.one 8 2 (.one 9 4 .nil)))))))))))
    (.split .hat 9 6 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5
    4 (.one 6 4 (.one 9 3 (.two 7 8 5 .nil)))))))))) (.split .hat 0 6 false false (.hubcap (.one 0
    4 (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.two 6 7 7 (.two 8 9 5 .nil)))))))))
    (.split .fan1 9 5 true false .reducible (.split .hat 8 5 false false (.hubcap (.one 0 4 (.one 1
    5 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.one 6 4 (.one 9 4 (.two 7 8 4 .nil))))))))))
    (.split .hat 1 5 false true (.split .hat 1 6 true false (.hubcap (.one 0 3 (.one 1 4 (.one 2 5
    (.one 3 5 (.one 4 5 (.one 5 4 (.one 6 4 (.one 7 4 (.two 8 9 6 .nil)))))))))) (.split .hat 2 5
    false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.two 6 7 7
    (.two 8 9 6 .nil))))))))) (.split .hat 3 6 true false .reducible (.split .hat 4 5 false false
    (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 4 (.one 4 5 (.one 5 4 (.two 6 7 7 (.two 8 9 6
    .nil))))))))) (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 5 (.one 5 4 (.two 6 7 6
    (.two 8 9 6 .nil))))))))))))) (.split .hat 5 5 false false (.similar 0 4 true) (.split .hat 2 6
    true false .reducible (.split .hat 4 6 true false .reducible (.split .hat 6 5 true false
    .reducible (.split .hat 0 5 true false .reducible (.split .fan1 7 5 true false .reducible
    (.split .fan1 8 5 true false .reducible (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5 (.one
    4 5 (.one 5 4 (.one 6 4 (.one 7 2 (.one 8 2 (.one 9 4 .nil)))))))))))))))))))))))))))

theorem hole16_ok :
    checkScript theRedpart theDruleFork [] c2holes goal16.1 goal16.2.1 goal16.2.2 hole16 =
      true := by
  decide +kernel

/-- Goal of hole 17 of the hub size 10 presentation. -/
def goal17 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 17 of the hub size 10 presentation. -/
def hole17 : Script :=
  (.similar 0 1 false)

theorem hole17_ok :
    checkScript theRedpart theDruleFork [] c2holes goal17.1 goal17.2.1 goal17.2.2 hole17 =
      true := by
  decide +kernel

/-- Goal of hole 18 of the hub size 10 presentation. -/
def goal18 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 18 of the hub size 10 presentation. -/
def hole18 : Script :=
  (.split .spoke 2 5 false false (.similar 0 6 false) (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one
    3 4 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.two 8 9 7 .nil)))))))))))

theorem hole18_ok :
    checkScript theRedpart theDruleFork [] c2holes goal18.1 goal18.2.1 goal18.2.2 hole18 =
      true := by
  decide +kernel

/-- Goal of hole 19 of the hub size 10 presentation. -/
def goal19 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 19 of the hub size 10 presentation. -/
def hole19 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.two 8
    9 7 .nil))))))))))

theorem hole19_ok :
    checkScript theRedpart theDruleFork [] c2holes goal19.1 goal19.2.1 goal19.2.2 hole19 =
      true := by
  decide +kernel

/-- Goal of hole 20 of the hub size 10 presentation. -/
def goal20 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 20 of the hub size 10 presentation. -/
def hole20 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 4 (.one 6 4 (.one 7 4 (.two 4 5 8 (.two 8 9 7
    .nil)))))))))

theorem hole20_ok :
    checkScript theRedpart theDruleFork [] c2holes goal20.1 goal20.2.1 goal20.2.2 hole20 =
      true := by
  decide +kernel

/-- Goal of hole 21 of the hub size 10 presentation. -/
def goal21 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 21 of the hub size 10 presentation. -/
def hole21 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 4 (.one 6 4 (.one 7 4 (.one 8 4 (.one 9 4 (.two 4
    5 6 .nil))))))))))

theorem hole21_ok :
    checkScript theRedpart theDruleFork [] c2holes goal21.1 goal21.2.1 goal21.2.2 hole21 =
      true := by
  decide +kernel

/-- Goal of hole 22 of the hub size 10 presentation. -/
def goal22 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 22 of the hub size 10 presentation. -/
def hole22 : Script :=
  (.split .spoke 1 5 false false (.similar 0 4 false) (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one
    3 4 (.one 5 5 (.one 7 4 (.two 4 6 7 (.two 8 9 7 .nil))))))))))

theorem hole22_ok :
    checkScript theRedpart theDruleFork [] c2holes goal22.1 goal22.2.1 goal22.2.2 hole22 =
      true := by
  decide +kernel

/-- Goal of hole 23 of the hub size 10 presentation. -/
def goal23 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 23 of the hub size 10 presentation. -/
def hole23 : Script :=
  (.hubcap (.one 1 5 (.one 3 5 (.one 5 5 (.one 7 4 (.two 0 2 7 (.two 4 6 7 (.two 8 9 7 .nil))))))))

theorem hole23_ok :
    checkScript theRedpart theDruleFork [] c2holes goal23.1 goal23.2.1 goal23.2.2 hole23 =
      true := by
  decide +kernel

/-- Goal of hole 24 of the hub size 10 presentation. -/
def goal24 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 24 of the hub size 10 presentation. -/
def hole24 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8
    9 7 .nil))))))))))

theorem hole24_ok :
    checkScript theRedpart theDruleFork [] c2holes goal24.1 goal24.2.1 goal24.2.2 hole24 =
      true := by
  decide +kernel

/-- Goal of hole 25 of the hub size 10 presentation. -/
def goal25 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 25 of the hub size 10 presentation. -/
def hole25 : Script :=
  (.split .spoke 5 6 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 3 (.one 5
    4 (.one 6 3 (.one 7 4 (.one 8 4 (.one 9 4 .nil))))))))))) (.split .spoke 7 6 false false
    (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 3 (.one 7 4 (.one
    8 2 (.one 9 4 .nil))))))))))) (.split .spoke 8 6 false false (.hubcap (.one 0 4 (.one 1 5 (.one
    2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 3 (.two 8 9 6 .nil)))))))))) (.split .spoke
    9 6 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4
    (.one 7 4 (.two 8 9 5 .nil)))))))))) (.split .hat 1 5 false false (.hubcap (.one 0 4 (.one 1 5
    (.one 2 4 (.one 3 5 (.one 5 5 (.one 7 4 (.two 4 6 7 (.two 8 9 6 .nil))))))))) (.split .hat 2 6
    true false .reducible (.split .hat 0 5 true false .reducible (.split .hat 3 5 false false
    (.hubcap (.one 0 4 (.one 1 5 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two
    8 9 7 .nil)))))))))) (.split .fan1 3 5 true false .reducible (.split .hat 4 5 false false
    (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 4 (.two
    8 9 7 .nil)))))))))) (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.two 4 6 7 (.two 5 7 8
    (.two 8 9 7 .nil))))))))))))))))))

theorem hole25_ok :
    checkScript theRedpart theDruleFork [] c2holes goal25.1 goal25.2.1 goal25.2.2 hole25 =
      true := by
  decide +kernel

/-- Goal of hole 26 of the hub size 10 presentation. -/
def goal26 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 26 of the hub size 10 presentation. -/
def hole26 : Script :=
  (.split .spoke 1 5 false false (.similar 0 3 true) (.hubcapCut (.one 0 4 (.one 1 4 (.one 3 4
    (.one 4 4 (.one 6 4 (.one 7 4 (.two 2 5 9 (.two 8 9 7 .nil)))))))) [.leaf, .leaf, .leaf, .leaf,
    .leaf, .leaf, (.node (.hole 0) (.node (.hole 1) (.node (.hole 2) (.node (.hole 3) (.node (.hole
    4) (.node (.hole 5) (.node (.hole 6) (.node (.hole 7) (.node (.hole 8) (.node (.hole 9) (.node
    (.hole 10) (.node (.hole 11) (.node (.hole 12) (.node (.hole 13) (.node (.hole 14) (.node
    (.hole 15) (.node (.hole 16) (.node (.hole 17) (.node (.hole 18) (.node (.hole 19) (.node
    (.hole 20) (.node (.hole 21) (.node (.hole 22) (.hole 23)))))))))))))))))))))))), .leaf]))

theorem hole26_ok :
    checkScript theRedpart theDruleFork [] c2holes goal26.1 goal26.2.1 goal26.2.2 hole26 =
      true := by
  decide +kernel

/-- Goal of hole 27 of the hub size 10 presentation. -/
def goal27 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 27 of the hub size 10 presentation. -/
def hole27 : Script :=
  (.hubcap (.one 2 4 (.one 3 5 (.one 4 4 (.one 7 4 (.two 0 5 8 (.two 1 6 8 (.two 8 9 7 .nil))))))))

theorem hole27_ok :
    checkScript theRedpart theDruleFork [] c2holes goal27.1 goal27.2.1 goal27.2.2 hole27 =
      true := by
  decide +kernel

/-- Goal of hole 28 of the hub size 10 presentation. -/
def goal28 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 28 of the hub size 10 presentation. -/
def hole28 : Script :=
  (.split .spoke 5 6 true false .reducible (.split .spoke 5 7 false false (.hubcap (.one 0 4 (.one
    1 5 (.one 2 5 (.one 3 5 (.one 4 4 (.one 5 2 (.one 6 3 (.one 7 4 (.one 8 4 (.one 9 4
    .nil))))))))))) (.split .spoke 7 6 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5
    (.one 4 4 (.one 5 4 (.one 6 2 (.one 7 4 (.one 8 2 (.one 9 4 .nil))))))))))) (.split .spoke 8 6
    false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 4 (.one 5 4 (.one 6 3
    (.one 7 3 (.one 8 4 (.one 9 3 .nil))))))))))) (.split .spoke 9 6 false false (.hubcap (.one 0 4
    (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 4 (.one 5 4 (.one 6 3 (.one 7 4 (.one 8 2 (.one 9 4
    .nil))))))))))) (.split .hat 1 5 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5
    (.one 4 4 (.one 5 4 (.one 6 3 (.one 7 4 (.two 8 9 6 .nil)))))))))) (.hubcap (.one 0 4 (.one 1 5
    (.one 3 5 (.one 5 4 (.one 6 3 (.one 7 4 (.two 2 4 8 (.two 8 9 7 .nil)))))))))))))))

theorem hole28_ok :
    checkScript theRedpart theDruleFork [] c2holes goal28.1 goal28.2.1 goal28.2.2 hole28 =
      true := by
  decide +kernel

/-- Goal of hole 29 of the hub size 10 presentation. -/
def goal29 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 29 of the hub size 10 presentation. -/
def hole29 : Script :=
  (.similar 0 3 true)

theorem hole29_ok :
    checkScript theRedpart theDruleFork [] c2holes goal29.1 goal29.2.1 goal29.2.2 hole29 =
      true := by
  decide +kernel

/-- Goal of hole 30 of the hub size 10 presentation. -/
def goal30 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 30 of the hub size 10 presentation. -/
def hole30 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 5 4 (.one 6 4 (.one 7 4 (.two 3 4 8 (.two 8 9 7
    .nil)))))))))

theorem hole30_ok :
    checkScript theRedpart theDruleFork [] c2holes goal30.1 goal30.2.1 goal30.2.2 hole30 =
      true := by
  decide +kernel

/-- The goals of the holes of part 1. -/
def part1Holes : List ScriptGoal :=
  [goal0, goal1, goal2, goal3, goal4, goal5, goal6, goal7, goal8, goal9, goal10, goal11, goal12,
    goal13, goal14, goal15, goal16, goal17, goal18, goal19, goal20, goal21, goal22, goal23, goal24,
    goal25, goal26, goal27, goal28, goal29, goal30]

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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present10
