/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present7.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present7Cuts

/-!
# Presentation for hub size 7, part 19

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 634 of the hub size 7 presentation. -/
def goal634 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr79 .pr59 (.cons
    .pr67 .pr69 (.cons .pr66 .pr59 (.cons .pr77 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 634 of the hub size 7 presentation. -/
def hole634 : Script :=
  (.split .spoke 2 7 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.two 3 4 3 (.two 5 6 3
    .nil)))))) (.split .spoke 3 6 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 0 (.one 3 2
    (.one 4 0 (.two 5 6 3 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 2 (.two 1 2 2
    (.two 3 4 3 (.two 5 6 3 .nil))))) (.split .hat 3 6 false false (.hubcap (.one 0 2 (.one 2 0
    (.one 5 1 (.two 1 6 4 (.two 3 4 3 .nil)))))) (.split .hat 4 5 false false (.hubcap (.one 0 2
    (.one 2 1 (.one 3 1 (.one 4 1 (.one 5 1 (.two 1 6 4 .nil))))))) (.split .hat 5 6 false false
    (.hubcap (.one 0 2 (.one 2 1 (.one 5 0 (.two 1 6 4 (.two 3 4 3 .nil)))))) (.split .hat 6 5
    false false (.hubcap (.one 0 2 (.two 1 2 3 (.two 3 4 3 (.two 5 6 2 .nil))))) (.split .fan1 1 5
    true false (.hubcap (.one 0 2 (.one 1 3 (.one 2 0 (.two 3 4 3 (.two 5 6 2 .nil)))))) (.split
    .fan1 2 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.two 3 4 3 (.two 5 6 3 .nil))))))
    (.split .fan2 6 5 true false .reducible (.split .fan1 3 6 true false (.hubcap (.one 0 2 (.one 1
    2 (.one 2 0 (.one 5 1 (.one 6 2 (.two 3 4 3 .nil))))))) (.split .fan1 4 5 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 1 (.one 4 1 (.one 5 1 (.one 6 2 .nil)))))))) (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 2 (.one 4 1 (.two 5 6 2 .nil)))))))))))))))))))

theorem hole634_ok :
    checkScript theRedpart theDruleFork [] c2holes goal634.1 goal634.2.1 goal634.2.2 hole634 =
      true := by
  decide +kernel

/-- Goal of hole 635 of the hub size 7 presentation. -/
def goal635 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr79 .pr59 (.cons
    .pr67 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 635 of the hub size 7 presentation. -/
def hole635 : Script :=
  (.split .spoke 2 7 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.two 3 4 2 (.two 5 6 4
    .nil)))))) (.split .spoke 3 6 false false (.hubcap (.one 0 2 (.one 2 0 (.one 3 1 (.two 1 6 6
    (.two 4 5 1 .nil)))))) (.hubcap (.one 0 2 (.one 5 0 (.two 1 2 3 (.two 3 4 2 (.two 3 6 4 (.two 4
    6 5 .nil)))))))))

theorem hole635_ok :
    checkScript theRedpart theDruleFork [] c2holes goal635.1 goal635.2.1 goal635.2.2 hole635 =
      true := by
  decide +kernel

/-- Goal of hole 636 of the hub size 7 presentation. -/
def goal636 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons
    .pr79 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 636 of the hub size 7 presentation. -/
def hole636 : Script :=
  (.similar 0 6 true)

theorem hole636_ok :
    checkScript theRedpart theDruleFork [] c2holes goal636.1 goal636.2.1 goal636.2.2 hole636 =
      true := by
  decide +kernel

/-- Goal of hole 637 of the hub size 7 presentation. -/
def goal637 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr69 (.cons
    .pr66 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 637 of the hub size 7 presentation. -/
def hole637 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.one 5 0 (.two 1 6 6 (.two 3 4 2 .nil))))))

theorem hole637_ok :
    checkScript theRedpart theDruleFork [] c2holes goal637.1 goal637.2.1 goal637.2.2 hole637 =
      true := by
  decide +kernel

/-- Goal of hole 638 of the hub size 7 presentation. -/
def goal638 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr55 (.cons
    .pr66 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 638 of the hub size 7 presentation. -/
def hole638 : Script :=
  (.split .spoke 3 6 false true (.split .spoke 4 6 false false (.hubcap (.one 0 2 (.one 2 0 (.one 3
    1 (.one 4 1 (.one 5 0 (.two 1 6 6 .nil))))))) (.split .fan1 1 5 true false .reducible (.split
    .fan2 3 5 true false .reducible (.split .hat 2 5 false false (.hubcap (.one 0 2 (.one 1 2 (.one
    2 0 (.one 3 2 (.two 4 5 1 (.two 4 6 4 (.two 5 6 4 .nil)))))))) (.hubcap (.one 0 2 (.one 1 4
    (.one 2 0 (.one 3 1 (.one 6 2 (.two 4 5 1 .nil))))))))))) (.split .spoke 4 6 false false
    (.similar 0 6 true) .reducible))

theorem hole638_ok :
    checkScript theRedpart theDruleFork [] c2holes goal638.1 goal638.2.1 goal638.2.2 hole638 =
      true := by
  decide +kernel

/-- Goal of hole 639 of the hub size 7 presentation. -/
def goal639 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))

/-- Hole 639 of the hub size 7 presentation. -/
def hole639 : Script :=
  (.similar 0 1 false)

theorem hole639_ok :
    checkScript theRedpart theDruleFork [] c2holes goal639.1 goal639.2.1 goal639.2.2 hole639 =
      true := by
  decide +kernel

/-- Goal of hole 640 of the hub size 7 presentation. -/
def goal640 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))

/-- Hole 640 of the hub size 7 presentation. -/
def hole640 : Script :=
  (.similar 0 2 false)

theorem hole640_ok :
    checkScript theRedpart theDruleFork [] c2holes goal640.1 goal640.2.1 goal640.2.2 hole640 =
      true := by
  decide +kernel

/-- Goal of hole 641 of the hub size 7 presentation. -/
def goal641 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))

/-- Hole 641 of the hub size 7 presentation. -/
def hole641 : Script :=
  (.similar 0 3 false)

theorem hole641_ok :
    checkScript theRedpart theDruleFork [] c2holes goal641.1 goal641.2.1 goal641.2.2 hole641 =
      true := by
  decide +kernel

/-- Goal of hole 642 of the hub size 7 presentation. -/
def goal642 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))

/-- Hole 642 of the hub size 7 presentation. -/
def hole642 : Script :=
  (.similar 0 4 false)

theorem hole642_ok :
    checkScript theRedpart theDruleFork [] c2holes goal642.1 goal642.2.1 goal642.2.2 hole642 =
      true := by
  decide +kernel

/-- Goal of hole 643 of the hub size 7 presentation. -/
def goal643 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons
    .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))))))

/-- Hole 643 of the hub size 7 presentation. -/
def hole643 : Script :=
  (.similar 0 5 false)

theorem hole643_ok :
    checkScript theRedpart theDruleFork [] c2holes goal643.1 goal643.2.1 goal643.2.2 hole643 =
      true := by
  decide +kernel

/-- Goal of hole 644 of the hub size 7 presentation. -/
def goal644 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons
    .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))

/-- Hole 644 of the hub size 7 presentation. -/
def hole644 : Script :=
  (.similar 0 6 false)

theorem hole644_ok :
    checkScript theRedpart theDruleFork [] c2holes goal644.1 goal644.2.1 goal644.2.2 hole644 =
      true := by
  decide +kernel

/-- Goal of hole 645 of the hub size 7 presentation. -/
def goal645 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons
    .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 645 of the hub size 7 presentation. -/
def hole645 : Script :=
  (.hubcap (.one 4 0 (.one 5 0 (.one 6 0 (.two 0 2 5 (.two 1 3 5 .nil))))))

theorem hole645_ok :
    checkScript theRedpart theDruleFork [] c2holes goal645.1 goal645.2.1 goal645.2.2 hole645 =
      true := by
  decide +kernel

/-- Goal of hole 646 of the hub size 7 presentation. -/
def goal646 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons
    .pr69 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 646 of the hub size 7 presentation. -/
def hole646 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 0 (.one 3 2 (.one 4 2 (.two 5 6 4 .nil)))))))

theorem hole646_ok :
    checkScript theRedpart theDruleFork [] c2holes goal646.1 goal646.2.1 goal646.2.2 hole646 =
      true := by
  decide +kernel

/-- Goal of hole 647 of the hub size 7 presentation. -/
def goal647 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr89 .pr59 (.cons
    .pr69 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 647 of the hub size 7 presentation. -/
def hole647 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 2 (.two 5 6 4 .nil)))))))

theorem hole647_ok :
    checkScript theRedpart theDruleFork [] c2holes goal647.1 goal647.2.1 goal647.2.2 hole647 =
      true := by
  decide +kernel

/-- Goal of hole 648 of the hub size 7 presentation. -/
def goal648 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons
    .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 648 of the hub size 7 presentation. -/
def hole648 : Script :=
  (.hubcap (.one 1 2 (.one 2 0 (.one 3 2 (.two 0 4 3 (.two 5 6 3 .nil))))))

theorem hole648_ok :
    checkScript theRedpart theDruleFork [] c2holes goal648.1 goal648.2.1 goal648.2.2 hole648 =
      true := by
  decide +kernel

/-- Goal of hole 649 of the hub size 7 presentation. -/
def goal649 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons
    .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 649 of the hub size 7 presentation. -/
def hole649 : Script :=
  (.hubcap (.one 2 0 (.one 4 0 (.one 6 0 (.two 0 5 5 (.two 1 3 5 .nil))))))

theorem hole649_ok :
    checkScript theRedpart theDruleFork [] c2holes goal649.1 goal649.2.1 goal649.2.2 hole649 =
      true := by
  decide +kernel

/-- Goal of hole 650 of the hub size 7 presentation. -/
def goal650 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 650 of the hub size 7 presentation. -/
def hole650 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 2 0 (.one 4 2 (.one 6 2 (.two 3 5 4 .nil)))))))

theorem hole650_ok :
    checkScript theRedpart theDruleFork [] c2holes goal650.1 goal650.2.1 goal650.2.2 hole650 =
      true := by
  decide +kernel

/-- Goal of hole 651 of the hub size 7 presentation. -/
def goal651 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 651 of the hub size 7 presentation. -/
def hole651 : Script :=
  (.hubcap (.one 1 0 (.one 2 0 (.two 0 4 3 (.two 3 5 6 (.two 3 6 5 (.two 5 6 4 .nil)))))))

theorem hole651_ok :
    checkScript theRedpart theDruleFork [] c2holes goal651.1 goal651.2.1 goal651.2.2 hole651 =
      true := by
  decide +kernel

/-- Goal of hole 652 of the hub size 7 presentation. -/
def goal652 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr79 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr79 (.cons .pr77 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 652 of the hub size 7 presentation. -/
def hole652 : Script :=
  (.hubcap (.one 1 0 (.one 2 0 (.two 0 4 3 (.two 3 5 6 (.two 3 6 5 (.two 5 6 4 .nil)))))))

theorem hole652_ok :
    checkScript theRedpart theDruleFork [] c2holes goal652.1 goal652.2.1 goal652.2.2 hole652 =
      true := by
  decide +kernel

/-- Goal of hole 653 of the hub size 7 presentation. -/
def goal653 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr77 .pr79 (.cons
    .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 653 of the hub size 7 presentation. -/
def hole653 : Script :=
  (.hubcap (.one 2 0 (.two 0 4 3 (.two 1 3 3 (.two 5 6 4 .nil)))))

theorem hole653_ok :
    checkScript theRedpart theDruleFork [] c2holes goal653.1 goal653.2.1 goal653.2.2 hole653 =
      true := by
  decide +kernel

/-- Goal of hole 654 of the hub size 7 presentation. -/
def goal654 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr77 .pr56 (.cons
    .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 654 of the hub size 7 presentation. -/
def hole654 : Script :=
  (.split .hat 4 6 false false (.hubcap (.one 1 2 (.one 2 0 (.two 3 6 3 (.two 0 4 3 (.two 0 5 4
    (.two 4 5 4 .nil))))))) (.split .hat 5 6 false false (.hubcap (.one 0 2 (.one 2 0 (.one 4 0
    (.two 1 3 5 (.two 5 6 3 .nil)))))) (.split .hat 5 5 true false (.hubcap (.one 0 1 (.one 1 2
    (.one 2 0 (.two 3 6 3 (.two 4 5 4 .nil)))))) (.split .spoke 0 7 false false (.hubcap (.one 0 0
    (.one 1 2 (.one 2 0 (.two 3 6 5 (.two 4 5 3 .nil)))))) (.split .hat 6 5 false false (.hubcap
    (.one 0 2 (.one 2 0 (.one 4 1 (.two 1 3 5 (.two 5 6 2 .nil)))))) (.hubcap (.one 1 2 (.one 2 0
    (.one 3 2 (.two 0 6 3 (.two 4 5 3 .nil)))))))))))

theorem hole654_ok :
    checkScript theRedpart theDruleFork [] c2holes goal654.1 goal654.2.1 goal654.2.2 hole654 =
      true := by
  decide +kernel

/-- Goal of hole 655 of the hub size 7 presentation. -/
def goal655 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 655 of the hub size 7 presentation. -/
def hole655 : Script :=
  (.similar 0 3 true)

theorem hole655_ok :
    checkScript theRedpart theDruleFork [] c2holes goal655.1 goal655.2.1 goal655.2.2 hole655 =
      true := by
  decide +kernel

/-- Goal of hole 656 of the hub size 7 presentation. -/
def goal656 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 656 of the hub size 7 presentation. -/
def hole656 : Script :=
  (.hubcap (.one 0 2 (.one 3 2 (.one 4 0 (.two 1 2 3 (.two 5 6 3 .nil))))))

theorem hole656_ok :
    checkScript theRedpart theDruleFork [] c2holes goal656.1 goal656.2.1 goal656.2.2 hole656 =
      true := by
  decide +kernel

/-- Goal of hole 657 of the hub size 7 presentation. -/
def goal657 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons
    .pr89 .pr59 .nil))))))))

/-- Hole 657 of the hub size 7 presentation. -/
def hole657 : Script :=
  (.hubcap (.one 0 2 (.one 3 2 (.one 6 0 (.two 1 2 3 (.two 4 5 3 .nil))))))

theorem hole657_ok :
    checkScript theRedpart theDruleFork [] c2holes goal657.1 goal657.2.1 goal657.2.2 hole657 =
      true := by
  decide +kernel

/-- Goal of hole 658 of the hub size 7 presentation. -/
def goal658 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr79 (.cons
    .pr67 .pr59 .nil))))))))

/-- Hole 658 of the hub size 7 presentation. -/
def hole658 : Script :=
  (.hubcap (.one 0 2 (.one 3 2 (.one 4 0 (.two 1 2 3 (.two 5 6 3 .nil))))))

theorem hole658_ok :
    checkScript theRedpart theDruleFork [] c2holes goal658.1 goal658.2.1 goal658.2.2 hole658 =
      true := by
  decide +kernel

/-- Goal of hole 659 of the hub size 7 presentation. -/
def goal659 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons
    .pr67 .pr79 .nil))))))))

/-- Hole 659 of the hub size 7 presentation. -/
def hole659 : Script :=
  (.hubcap (.one 0 2 (.one 3 2 (.one 6 0 (.two 1 2 3 (.two 4 5 3 .nil))))))

theorem hole659_ok :
    checkScript theRedpart theDruleFork [] c2holes goal659.1 goal659.2.1 goal659.2.2 hole659 =
      true := by
  decide +kernel

/-- Goal of hole 660 of the hub size 7 presentation. -/
def goal660 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr55 .pr55 (.cons .pr66 .pr55 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr79 .pr59
    (.cons6 .pr55 .pr55 (.cons .pr66 .pr55 (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 .nil))))))))

/-- Hole 660 of the hub size 7 presentation. -/
def hole660 : Script :=
  .reducible

theorem hole660_ok :
    checkScript theRedpart theDruleFork [] c2holes goal660.1 goal660.2.1 goal660.2.2 hole660 =
      true := by
  decide +kernel

/-- Goal of hole 661 of the hub size 7 presentation. -/
def goal661 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr55 (.cons6 .pr55 .pr55 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr79 .pr59
    (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr67
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 661 of the hub size 7 presentation. -/
def hole661 : Script :=
  .reducible

theorem hole661_ok :
    checkScript theRedpart theDruleFork [] c2holes goal661.1 goal661.2.1 goal661.2.2 hole661 =
      true := by
  decide +kernel

/-- Goal of hole 662 of the hub size 7 presentation. -/
def goal662 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr55 (.cons .pr66 .pr55 (.cons .pr89 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr79 .pr59
    (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr69 (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr67
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 662 of the hub size 7 presentation. -/
def hole662 : Script :=
  (.hubcap (.one 1 1 (.one 2 2 (.one 3 0 (.two 0 4 3 (.two 5 6 4 .nil))))))

theorem hole662_ok :
    checkScript theRedpart theDruleFork [] c2holes goal662.1 goal662.2.1 goal662.2.2 hole662 =
      true := by
  decide +kernel

/-- Goal of hole 663 of the hub size 7 presentation. -/
def goal663 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr55 (.cons .pr66 .pr55 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr77 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr79 .pr59
    (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr77
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 663 of the hub size 7 presentation. -/
def hole663 : Script :=
  (.hubcap (.one 1 1 (.one 2 2 (.one 3 2 (.one 4 0 (.one 6 0 (.two 0 5 5 .nil)))))))

theorem hole663_ok :
    checkScript theRedpart theDruleFork [] c2holes goal663.1 goal663.2.1 goal663.2.2 hole663 =
      true := by
  decide +kernel

/-- Goal of hole 664 of the hub size 7 presentation. -/
def goal664 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr55 (.cons .pr66 .pr55 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr77 .pr56 .nil))))))), (.cons .pr79 .pr59
    (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66
    .pr56 (.cons .pr77 .pr56 .nil))))))))

/-- Hole 664 of the hub size 7 presentation. -/
def hole664 : Script :=
  (.hubcap (.one 1 1 (.one 2 2 (.one 6 2 (.two 0 3 2 (.two 4 5 3 .nil))))))

theorem hole664_ok :
    checkScript theRedpart theDruleFork [] c2holes goal664.1 goal664.2.1 goal664.2.2 hole664 =
      true := by
  decide +kernel

/-- Goal of hole 665 of the hub size 7 presentation. -/
def goal665 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr55 (.cons .pr66 .pr55 (.cons .pr79 .pr59
    (.cons .pr77 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr79 .pr59
    (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr66
    .pr56 (.cons .pr66 .pr56 .nil))))))))

/-- Hole 665 of the hub size 7 presentation. -/
def hole665 : Script :=
  (.split .spoke 0 7 false false (.hubcap (.one 0 0 (.one 1 1 (.one 2 2 (.one 3 2 (.one 4 2 (.two 5
    6 3 .nil))))))) (.split .hat 3 5 false false (.hubcap (.one 1 1 (.one 2 2 (.one 3 1 (.two 0 4 3
    (.two 5 6 3 .nil)))))) (.split .fan1 2 6 true false .reducible (.split .hat 6 5 false false
    (.hubcap (.one 1 1 (.one 2 2 (.one 3 2 (.two 0 4 3 (.two 5 6 2 .nil)))))) (.split .hat 0 6
    false false (.hubcap (.one 1 1 (.one 2 2 (.one 4 2 (.two 0 3 2 (.two 5 6 3 .nil)))))) (.split
    .fan1 3 5 false false (.hubcap (.one 1 1 (.one 2 2 (.one 3 1 (.two 0 4 3 (.two 5 6 3 .nil))))))
    (.split .fan1 0 5 false false (.hubcap (.one 1 1 (.one 2 2 (.one 3 2 (.two 0 5 2 (.two 4 6 3
    .nil)))))) (.split .hat 5 5 true false (.hubcap (.one 1 1 (.one 2 2 (.one 3 2 (.one 6 1 (.two 0
    4 3 (.two 0 5 3 (.two 4 5 3 .nil)))))))) (.split .hat 0 5 false false (.hubcap (.one 0 1 (.one
    1 1 (.one 2 2 (.one 3 2 (.one 4 1 (.two 5 6 3 .nil))))))) (.hubcap (.one 0 2 (.one 1 1 (.one 2
    2 (.one 3 2 (.one 5 1 (.two 4 6 2 .nil))))))))))))))))

theorem hole665_ok :
    checkScript theRedpart theDruleFork [] c2holes goal665.1 goal665.2.1 goal665.2.2 hole665 =
      true := by
  decide +kernel

/-- Goal of hole 666 of the hub size 7 presentation. -/
def goal666 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr55 (.cons .pr66 .pr55 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr79 .pr59
    (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66
    .pr56 (.cons .pr66 .pr56 .nil))))))))

/-- Hole 666 of the hub size 7 presentation. -/
def hole666 : Script :=
  (.split .hat 4 5 true false .reducible (.split .spoke 0 7 false false (.hubcap (.one 0 0 (.one 1
    1 (.one 2 2 (.two 3 4 3 (.two 5 6 4 .nil)))))) (.split .hat 3 6 false false (.hubcap (.one 1 1
    (.one 2 2 (.one 3 0 (.two 0 4 3 (.two 5 6 4 .nil)))))) (.split .fan1 5 6 false false (.hubcap
    (.one 1 1 (.one 2 2 (.one 5 3 (.two 0 4 2 (.two 3 6 2 .nil)))))) (.split .fan1 5 5 true false
    (.hubcap (.one 0 1 (.one 1 1 (.one 2 2 (.one 5 1 (.one 6 2 (.two 3 4 3 .nil))))))) (.split .hat
    3 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 2 (.one 6 1
    .nil)))))))) (.split .fan1 2 6 true false .reducible (.split .hat 5 5 false false (.hubcap
    (.one 0 2 (.one 1 1 (.one 2 2 (.one 5 2 (.one 6 1 (.two 3 4 2 .nil))))))) (.hubcap (.one 0 1
    (.one 1 1 (.one 2 2 (.one 3 2 (.one 4 1 (.one 5 2 (.one 6 1 .nil))))))))))))))))

theorem hole666_ok :
    checkScript theRedpart theDruleFork [] c2holes goal666.1 goal666.2.1 goal666.2.2 hole666 =
      true := by
  decide +kernel

/-- Goal of hole 667 of the hub size 7 presentation. -/
def goal667 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr89 .pr59 (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr89 .pr59
    (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr67
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 667 of the hub size 7 presentation. -/
def hole667 : Script :=
  (.hubcap (.one 0 0 (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 2 (.two 5 6 4 .nil)))))))

theorem hole667_ok :
    checkScript theRedpart theDruleFork [] c2holes goal667.1 goal667.2.1 goal667.2.2 hole667 =
      true := by
  decide +kernel

/-- Goal of hole 668 of the hub size 7 presentation. -/
def goal668 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr69 (.cons .pr89 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr69 (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr67
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 668 of the hub size 7 presentation. -/
def hole668 : Script :=
  (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 0 (.one 4 2 (.two 5 6 4 .nil)))))))

theorem hole668_ok :
    checkScript theRedpart theDruleFork [] c2holes goal668.1 goal668.2.1 goal668.2.2 hole668 =
      true := by
  decide +kernel

/-- Goal of hole 669 of the hub size 7 presentation. -/
def goal669 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr77 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr77
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 669 of the hub size 7 presentation. -/
def hole669 : Script :=
  (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 0 (.one 5 4 (.one 6 0 .nil))))))))

theorem hole669_ok :
    checkScript theRedpart theDruleFork [] c2holes goal669.1 goal669.2.1 goal669.2.2 hole669 =
      true := by
  decide +kernel

/-- Goal of hole 670 of the hub size 7 presentation. -/
def goal670 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr66 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr66 (.cons6 .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 670 of the hub size 7 presentation. -/
def hole670 : Script :=
  (.split .hat 1 5 true false .reducible (.split .spoke 4 6 false false (.hubcap (.one 1 1 (.one 2
    1 (.one 3 2 (.two 0 4 3 (.two 5 6 3 .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0
    1 (.one 1 1 (.one 2 1 (.one 3 2 (.one 6 2 (.two 4 5 3 .nil))))))) (.split .hat 3 5 true false
    (.hubcap (.one 1 1 (.one 2 1 (.two 3 6 3 (.two 0 4 3 (.two 0 5 4 (.two 4 5 4 .nil)))))))
    (.split .hat 4 6 false false (.hubcap (.one 1 1 (.one 2 1 (.one 3 1 (.two 0 4 3 (.two 5 6 4
    .nil)))))) (.split .hat 5 5 false false (.hubcap (.one 1 1 (.one 2 1 (.one 3 2 (.two 0 6 3
    (.two 4 5 3 .nil)))))) (.hubcap (.one 0 1 (.one 1 1 (.one 2 1 (.two 3 4 3 (.two 5 6 4
    .nil))))))))))))

theorem hole670_ok :
    checkScript theRedpart theDruleFork [] c2holes goal670.1 goal670.2.1 goal670.2.2 hole670 =
      true := by
  decide +kernel

/-- Goal of hole 671 of the hub size 7 presentation. -/
def goal671 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr66 (.cons .pr79 .pr55
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr79 (.cons6 .pr55 .pr66 (.cons .pr77 .pr55 (.cons .pr67 .pr59 (.cons .pr66
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 671 of the hub size 7 presentation. -/
def hole671 : Script :=
  .reducible

theorem hole671_ok :
    checkScript theRedpart theDruleFork [] c2holes goal671.1 goal671.2.1 goal671.2.2 hole671 =
      true := by
  decide +kernel

/-- Goal of hole 672 of the hub size 7 presentation. -/
def goal672 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr66 (.cons .pr79 .pr59
    (.cons .pr77 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr79 (.cons6 .pr55 .pr66 (.cons .pr77 .pr69 (.cons .pr77 .pr59 (.cons .pr66
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 672 of the hub size 7 presentation. -/
def hole672 : Script :=
  (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 1 (.one 4 2 (.two 5 6 3 .nil)))))))

theorem hole672_ok :
    checkScript theRedpart theDruleFork [] c2holes goal672.1 goal672.2.1 goal672.2.2 hole672 =
      true := by
  decide +kernel

/-- Goal of hole 673 of the hub size 7 presentation. -/
def goal673 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr66 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr77 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr79 (.cons6 .pr55 .pr66 (.cons .pr77 .pr69 (.cons .pr66 .pr59 (.cons .pr66
    .pr56 (.cons .pr77 .pr56 .nil))))))))

/-- Hole 673 of the hub size 7 presentation. -/
def hole673 : Script :=
  (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.two 3 6 3 (.two 4 5 3 .nil))))))

theorem hole673_ok :
    checkScript theRedpart theDruleFork [] c2holes goal673.1 goal673.2.1 goal673.2.2 hole673 =
      true := by
  decide +kernel

/-- Goal of hole 674 of the hub size 7 presentation. -/
def goal674 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr66 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr79 (.cons6 .pr55 .pr66 (.cons .pr77 .pr69 (.cons .pr66 .pr59 (.cons .pr66
    .pr56 (.cons .pr66 .pr56 .nil))))))))

/-- Hole 674 of the hub size 7 presentation. -/
def hole674 : Script :=
  (.split .hat 1 5 true false (.hubcap (.one 1 1 (.one 2 1 (.two 0 4 3 (.two 3 5 4 (.two 3 6 3
    (.two 5 6 4 .nil))))))) (.split .hat 5 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1
    (.two 3 6 3 (.two 4 5 3 .nil)))))) (.split .hat 1 6 false false (.hubcap (.one 0 1 (.one 1 1
    (.one 2 1 (.two 3 4 3 (.two 5 6 4 .nil)))))) (.split .hat 4 6 false false (.hubcap (.one 0 2
    (.one 1 1 (.one 2 1 (.two 3 4 2 (.two 5 6 4 .nil)))))) (.split .hat 6 5 false false (.hubcap
    (.one 0 2 (.one 1 1 (.one 2 1 (.two 3 4 3 (.two 5 6 3 .nil)))))) (.hubcap (.one 0 2 (.one 1 1
    (.one 2 1 (.one 3 1 (.one 4 1 (.one 5 3 (.one 6 1 .nil)))))))))))))

theorem hole674_ok :
    checkScript theRedpart theDruleFork [] c2holes goal674.1 goal674.2.1 goal674.2.2 hole674 =
      true := by
  decide +kernel

/-- Goal of hole 675 of the hub size 7 presentation. -/
def goal675 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr77 .pr59 (.cons6 .pr59 .pr79 (.cons6 .pr55 .pr79 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons6 .pr56 .pr55 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr79 (.cons6 .pr55 .pr79 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons6 .pr56
    .pr55 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 675 of the hub size 7 presentation. -/
def hole675 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 2 (.one 6 2 (.two 4
    5 2 .nil))))))) (.split .fan1 4 5 true false .reducible (.split .spoke 6 6 false false (.hubcap
    (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 2 (.two 5 6 2 .nil))))))) (.split .fan1 6 5
    true false .reducible (.split .hat 1 6 false false (.hubcap (.one 0 1 (.one 1 1 (.one 2 1 (.one
    3 2 (.one 4 2 (.one 5 1 (.one 6 2 .nil)))))))) (.split .hat 1 5 true false (.hubcap (.one 0 2
    (.one 1 1 (.one 2 1 (.one 5 1 (.one 6 2 (.two 3 4 3 .nil))))))) (.split .hat 3 6 false false
    (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 1 (.one 4 2 (.one 5 1 (.one 6 2 .nil))))))))
    (.split .hat 3 5 true false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 5 1 (.one 6 2 (.two 3
    4 3 .nil))))))) (.split .hat 4 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 1
    (.one 4 2 (.one 5 1 (.one 6 2 .nil)))))))) (.split .hat 4 5 true false (.hubcap (.one 0 2 (.one
    1 1 (.one 2 1 (.one 3 1 (.one 4 2 (.one 5 1 (.one 6 2 .nil)))))))) (.split .hat 5 5 false false
    (.hubcap (.one 1 1 (.one 2 1 (.one 3 2 (.one 5 1 (.one 6 2 (.two 0 4 3 .nil))))))) (.hubcap
    (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 1 (.one 4 2 (.one 5 1 (.one 6 2 .nil)))))))))))))))))))

theorem hole675_ok :
    checkScript theRedpart theDruleFork [] c2holes goal675.1 goal675.2.1 goal675.2.2 hole675 =
      true := by
  decide +kernel

/-- Goal of hole 676 of the hub size 7 presentation. -/
def goal676 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr77 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr79 (.cons6 .pr55 .pr79 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons6 .pr56
    .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 676 of the hub size 7 presentation. -/
def hole676 : Script :=
  (.split .spoke 6 6 false false (.similar 0 3 false) (.split .hat 1 6 false false (.hubcap (.one 1
    1 (.one 2 1 (.one 3 2 (.one 5 2 (.one 6 1 (.two 0 4 3 .nil))))))) (.split .hat 1 5 true false
    (.hubcap (.one 1 1 (.one 2 1 (.one 4 2 (.one 5 2 (.one 6 1 (.two 0 3 3 .nil))))))) (.split .hat
    3 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 1 (.one 4 2 (.one 5 2 (.one 6 1
    .nil)))))))) (.split .hat 5 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 2
    (.one 4 1 (.one 5 2 (.one 6 1 .nil)))))))) (.split .hat 6 5 false false (.hubcap (.one 0 2
    (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 2 (.two 5 6 2 .nil))))))) (.hubcap (.one 1 1 (.one 2 1
    (.one 3 2 (.one 4 2 (.one 6 1 (.two 0 5 3 .nil)))))))))))))

theorem hole676_ok :
    checkScript theRedpart theDruleFork [] c2holes goal676.1 goal676.2.1 goal676.2.2 hole676 =
      true := by
  decide +kernel

/-- Goal of hole 677 of the hub size 7 presentation. -/
def goal677 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr66 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr79 (.cons6 .pr55 .pr79 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons6 .pr56
    .pr69 (.cons .pr67 .pr66 .nil))))))))

/-- Hole 677 of the hub size 7 presentation. -/
def hole677 : Script :=
  (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 1 (.two 5 6 3 .nil)))))))

theorem hole677_ok :
    checkScript theRedpart theDruleFork [] c2holes goal677.1 goal677.2.1 goal677.2.2 hole677 =
      true := by
  decide +kernel

/-- Goal of hole 678 of the hub size 7 presentation. -/
def goal678 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr69 (.cons .pr79 .pr79
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr79 (.cons6 .pr55 .pr79 (.cons .pr77 .pr79 (.cons .pr66 .pr59 (.cons6 .pr56
    .pr69 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 678 of the hub size 7 presentation. -/
def hole678 : Script :=
  (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 4 1 (.two 3 5 4 (.two 3 6 3 (.two 5 6 4 .nil))))))))

theorem hole678_ok :
    checkScript theRedpart theDruleFork [] c2holes goal678.1 goal678.2.1 goal678.2.2 hole678 =
      true := by
  decide +kernel

/-- Goal of hole 679 of the hub size 7 presentation. -/
def goal679 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr69 (.cons .pr79 .pr55
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr79 (.cons6 .pr55 .pr79 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons6 .pr56
    .pr69 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 679 of the hub size 7 presentation. -/
def hole679 : Script :=
  (.hubcap (.one 1 1 (.one 2 1 (.one 4 1 (.two 0 3 3 (.two 5 6 4 .nil))))))

theorem hole679_ok :
    checkScript theRedpart theDruleFork [] c2holes goal679.1 goal679.2.1 goal679.2.2 hole679 =
      true := by
  decide +kernel

/-- Goal of hole 680 of the hub size 7 presentation. -/
def goal680 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr79 (.cons6 .pr55 .pr79 (.cons .pr77 .pr66 (.cons .pr66 .pr59 (.cons6 .pr56
    .pr69 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 680 of the hub size 7 presentation. -/
def hole680 : Script :=
  (.split .hat 4 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 1 (.one 4 1 (.two 5 6
    4 .nil))))))) (.split .hat 4 5 true false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 4 1
    (.two 3 5 4 (.two 3 6 3 (.two 5 6 4 .nil)))))))) (.split .spoke 6 6 false false (.hubcap (.one
    0 2 (.one 1 1 (.one 2 1 (.one 4 1 (.one 6 2 (.two 3 5 3 .nil))))))) (.split .hat 1 6 false
    false (.hubcap (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 1 (.one 6 1 (.two 0 5 4 .nil)))))))
    (.split .hat 1 5 true false (.hubcap (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 1 (.one 6 1 (.two 0
    5 4 .nil))))))) (.split .hat 5 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 2
    (.one 4 1 (.one 5 2 (.one 6 1 .nil)))))))) (.split .fan1 5 6 true false .reducible (.split .hat
    0 6 false false (.hubcap (.one 0 1 (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 1 (.one 5 3 (.one 6 1
    .nil)))))))) (.split .hat 0 5 true false (.hubcap (.one 0 1 (.one 1 1 (.one 2 1 (.one 3 2 (.one
    4 1 (.one 5 3 (.one 6 1 .nil)))))))) (.split .fan1 0 5 false false (.hubcap (.one 0 1 (.one 1 1
    (.one 2 1 (.one 3 2 (.one 4 1 (.one 5 3 (.one 6 1 .nil)))))))) (.split .fan1 3 5 false false
    (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 1 (.one 4 1 (.one 5 3 (.one 6 1 .nil))))))))
    (.split .fan1 4 5 false false (.hubcap (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 1 (.one 6 1 (.two
    0 5 4 .nil))))))) (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 1 (.one 4 1 (.one 5 3 (.one 6
    1 .nil))))))))))))))))))))

theorem hole680_ok :
    checkScript theRedpart theDruleFork [] c2holes goal680.1 goal680.2.1 goal680.2.2 hole680 =
      true := by
  decide +kernel

/-- Goal of hole 681 of the hub size 7 presentation. -/
def goal681 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59
    (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr55 (.cons .pr79 .pr55 (.cons .pr67 .pr59 (.cons .pr67
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 681 of the hub size 7 presentation. -/
def hole681 : Script :=
  .reducible

theorem hole681_ok :
    checkScript theRedpart theDruleFork [] c2holes goal681.1 goal681.2.1 goal681.2.2 hole681 =
      true := by
  decide +kernel

/-- Goal of hole 682 of the hub size 7 presentation. -/
def goal682 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59
    (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr67 .pr59 (.cons .pr77
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 682 of the hub size 7 presentation. -/
def hole682 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 4 0 (.one 6 0 (.two 3 5 5 .nil)))))))

theorem hole682_ok :
    checkScript theRedpart theDruleFork [] c2holes goal682.1 goal682.2.1 goal682.2.2 hole682 =
      true := by
  decide +kernel

/-- Goal of hole 683 of the hub size 7 presentation. -/
def goal683 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59
    (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr67 .pr59 (.cons .pr66
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 683 of the hub size 7 presentation. -/
def hole683 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 2 1 (.two 3 6 3 (.two 4 5 4 .nil))))))

theorem hole683_ok :
    checkScript theRedpart theDruleFork [] c2holes goal683.1 goal683.2.1 goal683.2.2 hole683 =
      true := by
  decide +kernel

/-- Goal of hole 684 of the hub size 7 presentation. -/
def goal684 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr77 .pr59 (.cons .pr66
    .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 684 of the hub size 7 presentation. -/
def hole684 : Script :=
  (.hubcap (.one 1 2 (.one 2 1 (.one 4 2 (.two 0 3 2 (.two 5 6 3 .nil))))))

theorem hole684_ok :
    checkScript theRedpart theDruleFork [] c2holes goal684.1 goal684.2.1 goal684.2.2 hole684 =
      true := by
  decide +kernel

/-- Goal of hole 685 of the hub size 7 presentation. -/
def goal685 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr66 .pr59 (.cons .pr66
    .pr56 (.cons .pr77 .pr56 .nil))))))))

/-- Hole 685 of the hub size 7 presentation. -/
def hole685 : Script :=
  (.split .spoke 3 7 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 0 (.one 6 2 (.two 4
    5 3 .nil))))))) (.split .hat 1 5 false false (.hubcap (.one 0 1 (.one 1 2 (.one 2 1 (.two 3 6 3
    (.two 4 5 3 .nil)))))) (.split .fan1 1 6 true false .reducible (.split .hat 4 6 false false
    (.hubcap (.one 1 2 (.one 2 1 (.one 6 2 (.two 0 3 2 (.two 4 5 3 .nil)))))) (.split .hat 5 5
    false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.two 3 6 3 (.two 4 5 2 .nil)))))) (.split
    .fan1 5 5 true false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 4 2 (.one 5 1 (.two 3 6 2
    .nil))))))) (.split .hat 4 5 true false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 4 1 (.one
    5 1 (.two 3 6 3 .nil))))))) (.split .hat 6 5 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1
    (.one 3 1 (.one 4 1 (.one 5 2 (.one 6 1 .nil)))))))) (.split .fan1 5 6 true false .reducible
    (.split .fan1 4 5 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 1 (.one 4 1 (.one
    5 1 (.one 6 2 .nil)))))))) (.split .hat 3 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1
    (.one 4 1 (.one 5 2 (.two 3 6 2 .nil))))))) (.split .fan1 3 5 false false (.hubcap (.one 0 2
    (.one 1 2 (.one 2 1 (.one 4 1 (.one 5 2 (.two 3 6 2 .nil))))))) (.hubcap (.one 0 1 (.one 1 2
    (.one 2 1 (.one 3 1 (.one 4 1 (.one 5 2 (.one 6 2 .nil))))))))))))))))))))

theorem hole685_ok :
    checkScript theRedpart theDruleFork [] c2holes goal685.1 goal685.2.1 goal685.2.2 hole685 =
      true := by
  decide +kernel

/-- Goal of hole 686 of the hub size 7 presentation. -/
def goal686 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons6 .pr59 .pr69 (.cons6 .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr66 .pr59 (.cons .pr66
    .pr56 (.cons .pr66 .pr56 .nil))))))))

/-- Hole 686 of the hub size 7 presentation. -/
def hole686 : Script :=
  (.split .hat 0 5 true false .reducible (.split .spoke 3 7 false false (.hubcap (.one 1 2 (.one 2
    1 (.one 3 0 (.two 0 4 3 (.two 5 6 4 .nil)))))) (.split .hat 1 6 false false (.hubcap (.one 0 0
    (.one 1 2 (.one 2 1 (.two 3 4 3 (.two 5 6 4 .nil)))))) (.split .fan1 4 5 true false (.hubcap
    (.one 1 2 (.one 2 1 (.one 6 1 (.two 0 4 2 (.two 3 5 4 .nil)))))) (.split .hat 6 5 false false
    (.hubcap (.one 1 2 (.one 2 1 (.two 3 6 3 (.two 0 4 3 (.two 0 5 3 (.two 4 5 3 .nil)))))))
    (.split .hat 1 5 false false (.hubcap (.one 1 2 (.one 2 1 (.one 3 1 (.two 0 4 2 (.two 5 6 4
    .nil)))))) (.split .fan1 1 6 true false .reducible (.split .fan1 5 5 true false .reducible
    (.split .hat 4 5 false false (.hubcap (.one 1 2 (.one 2 1 (.one 3 1 (.one 4 1 (.one 6 1 (.two 0
    5 4 .nil))))))) (.split .fan2 3 5 true false .reducible (.split .hat 5 5 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 1 (.one 6 1 (.two 4 5 3 .nil))))))) (.hubcap (.one 0 1
    (.one 1 2 (.one 2 1 (.one 3 1 (.one 4 1 (.one 5 3 (.one 6 1 .nil)))))))))))))))))))

theorem hole686_ok :
    checkScript theRedpart theDruleFork [] c2holes goal686.1 goal686.2.1 goal686.2.2 hole686 =
      true := by
  decide +kernel

/-- Goal of hole 687 of the hub size 7 presentation. -/
def goal687 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr79 .pr59
    (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 687 of the hub size 7 presentation. -/
def hole687 : Script :=
  (.split .spoke 5 6 false false (.similar 1 4 false) (.split .spoke 6 6 false false (.similar 1 3
    false) (.split .hat 6 5 true false (.similar 0 4 false) (.hubcap (.one 0 4 (.one 3 2 (.one 4 0
    (.two 1 2 2 (.two 5 6 2 .nil)))))))))

theorem hole687_ok :
    checkScript theRedpart theDruleFork [] c2holes goal687.1 goal687.2.1 goal687.2.2 hole687 =
      true := by
  decide +kernel

/-- Goal of hole 688 of the hub size 7 presentation. -/
def goal688 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons
    .pr89 .pr59 .nil))))))))

/-- Hole 688 of the hub size 7 presentation. -/
def hole688 : Script :=
  (.similar 0 3 true)

theorem hole688_ok :
    checkScript theRedpart theDruleFork [] c2holes goal688.1 goal688.2.1 goal688.2.2 hole688 =
      true := by
  decide +kernel

/-- The goals of the holes of part 19. -/
def part19Holes : List ScriptGoal :=
  [goal634, goal635, goal636, goal637, goal638, goal639, goal640, goal641, goal642, goal643,
    goal644, goal645, goal646, goal647, goal648, goal649, goal650, goal651, goal652, goal653,
    goal654, goal655, goal656, goal657, goal658, goal659, goal660, goal661, goal662, goal663,
    goal664, goal665, goal666, goal667, goal668, goal669, goal670, goal671, goal672, goal673,
    goal674, goal675, goal676, goal677, goal678, goal679, goal680, goal681, goal682, goal683,
    goal684, goal685, goal686, goal687, goal688]

theorem part19Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part19Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole634_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole635_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole636_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole637_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole638_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole639_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole640_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole641_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole642_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole643_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole644_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole645_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole646_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole647_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole648_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole649_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole650_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole651_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole652_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole653_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole654_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole655_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole656_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole657_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole658_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole659_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole660_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole661_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole662_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole663_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole664_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole665_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole666_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole667_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole668_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole669_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole670_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole671_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole672_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole673_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole674_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole675_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole676_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole677_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole678_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole679_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole680_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole681_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole682_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole683_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole684_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole685_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole686_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole687_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole688_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
