/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present8.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present8Cuts

/-!
# Presentation for hub size 8, part 16

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the presentation script for hub size 8, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Goal of hole 628 of the hub size 8 presentation. -/
def goal628 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr69 (.cons .pr55 .pr55
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 628 of the hub size 8 presentation. -/
def hole628 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 0 (.one 5 3 (.one 6 1 (.one 7
    3 (.two 3 4 6 .nil)))))))) (.split .hat 3 5 false false (.hubcap (.one 4 4 (.one 5 3 (.one 6 1
    (.one 7 3 (.two 0 1 6 (.two 2 3 3 .nil))))))) (.split .hat 2 6 false false (.hubcap (.one 0 3
    (.one 5 3 (.one 6 1 (.one 7 3 (.two 1 2 3 (.two 3 4 7 .nil))))))) (.split .hat 4 6 false false
    (.hubcap (.one 0 3 (.one 1 4 (.one 4 3 (.one 5 3 (.one 6 1 (.one 7 3 (.two 2 3 3 .nil))))))))
    (.split .hat 6 5 false false (.split .spoke 6 8 false false (.hubcap (.one 2 2 (.one 5 3 (.one
    6 0 (.one 7 3 (.two 0 1 6 (.two 3 4 6 .nil))))))) (.split .hat 1 6 false false (.hubcap (.one 0
    3 (.one 1 2 (.one 2 2 (.one 5 3 (.one 6 1 (.one 7 3 (.two 3 4 6 .nil)))))))) (.split .hat 1 5
    true false (.hubcap (.one 0 3 (.one 2 1 (.one 5 3 (.one 7 3 (.two 1 6 4 (.two 3 4 6 .nil)))))))
    (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 5 3 (.one 6 1 (.one 7
    3 (.two 3 4 6 .nil)))))))) (.hubcap (.one 0 3 (.one 2 2 (.one 5 3 (.one 7 3 (.two 1 6 4 (.two 3
    4 5 .nil))))))))))) (.split .fan1 3 6 true false .reducible (.split .spoke 6 8 false false
    (.hubcap (.one 2 1 (.one 5 3 (.one 6 0 (.one 7 3 (.two 0 1 6 (.two 3 4 7 .nil))))))) (.split
    .hat 1 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 5 3 (.one 6 1 (.one 7 3 (.two
    3 4 7 .nil)))))))) (.split .hat 2 5 true false (.hubcap (.one 2 1 (.one 5 3 (.one 6 1 (.one 7 3
    (.two 0 1 6 (.two 3 4 6 .nil))))))) (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 1 2
    (.one 2 1 (.one 5 3 (.one 6 1 (.one 7 3 (.two 3 4 7 .nil)))))))) (.split .fan1 0 6 true false
    .reducible (.split .hat 7 5 true false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 5 3 (.one 6
    1 (.one 7 3 (.two 3 4 7 .nil)))))))) (.split .hat 4 5 false false (.hubcap (.one 0 2 (.one 2 1
    (.one 4 3 (.one 5 3 (.one 6 1 (.one 7 3 (.two 1 3 7 .nil)))))))) (.hubcap (.one 0 2 (.one 2 1
    (.one 4 4 (.one 5 3 (.one 6 1 (.one 7 3 (.two 1 3 6 .nil)))))))))))))))))))))

theorem hole628_ok :
    checkScript theRedpart theDruleFork [] c2holes goal628.1 goal628.2.1 goal628.2.2 hole628 =
      true := by
  decide +kernel

/-- Goal of hole 629 of the hub size 8 presentation. -/
def goal629 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr55 .pr69 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 629 of the hub size 8 presentation. -/
def hole629 : Script :=
  (.split .spoke 3 6 false false (.similar 0 3 true) (.split .hat 1 6 false false (.hubcap (.one 0
    3 (.one 5 3 (.one 6 1 (.one 7 3 (.two 1 4 5 (.two 2 3 5 .nil))))))) (.split .hat 1 5 true false
    (.hubcap (.one 0 4 (.one 2 2 (.one 4 4 (.one 5 3 (.one 6 1 (.one 7 3 (.two 1 3 3 .nil))))))))
    (.split .spoke 6 8 false false (.hubcap (.one 2 3 (.one 5 3 (.one 6 0 (.one 7 3 (.two 0 4 7
    (.two 1 3 4 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 2 2 (.one 4 4
    (.one 5 3 (.one 6 1 (.one 7 3 (.two 1 3 4 .nil)))))))) (.hubcap (.one 3 1 (.one 5 3 (.one 6 1
    (.one 7 3 (.two 0 4 7 (.two 1 2 5 .nil))))))))))))

theorem hole629_ok :
    checkScript theRedpart theDruleFork [] c2holes goal629.1 goal629.2.1 goal629.2.2 hole629 =
      true := by
  decide +kernel

/-- Goal of hole 630 of the hub size 8 presentation. -/
def goal630 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 630 of the hub size 8 presentation. -/
def hole630 : Script :=
  (.hubcap (.one 1 0 (.one 2 2 (.one 6 4 (.one 7 3 (.two 0 5 5 (.two 3 4 6 .nil)))))))

theorem hole630_ok :
    checkScript theRedpart theDruleFork [] c2holes goal630.1 goal630.2.1 goal630.2.2 hole630 =
      true := by
  decide +kernel

/-- Goal of hole 631 of the hub size 8 presentation. -/
def goal631 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 631 of the hub size 8 presentation. -/
def hole631 : Script :=
  (.hubcap (.one 2 2 (.one 3 0 (.one 5 3 (.one 6 4 (.two 0 1 6 (.two 4 7 5 .nil)))))))

theorem hole631_ok :
    checkScript theRedpart theDruleFork [] c2holes goal631.1 goal631.2.1 goal631.2.2 hole631 =
      true := by
  decide +kernel

/-- Goal of hole 632 of the hub size 8 presentation. -/
def goal632 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr69
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 632 of the hub size 8 presentation. -/
def hole632 : Script :=
  (.hubcap (.one 0 2 (.one 5 3 (.one 6 2 (.one 7 3 (.two 1 2 4 (.two 3 4 6 .nil)))))))

theorem hole632_ok :
    checkScript theRedpart theDruleFork [] c2holes goal632.1 goal632.2.1 goal632.2.2 hole632 =
      true := by
  decide +kernel

/-- Goal of hole 633 of the hub size 8 presentation. -/
def goal633 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr69
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr79 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 633 of the hub size 8 presentation. -/
def hole633 : Script :=
  (.hubcap (.one 4 2 (.one 5 3 (.one 6 2 (.one 7 3 (.two 0 1 6 (.two 2 3 4 .nil)))))))

theorem hole633_ok :
    checkScript theRedpart theDruleFork [] c2holes goal633.1 goal633.2.1 goal633.2.2 hole633 =
      true := by
  decide +kernel

/-- Goal of hole 634 of the hub size 8 presentation. -/
def goal634 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr59
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr66 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 634 of the hub size 8 presentation. -/
def hole634 : Script :=
  (.hubcap (.one 2 2 (.one 6 2 (.two 0 1 5 (.two 3 4 6 (.two 5 7 5 .nil))))))

theorem hole634_ok :
    checkScript theRedpart theDruleFork [] c2holes goal634.1 goal634.2.1 goal634.2.2 hole634 =
      true := by
  decide +kernel

/-- Goal of hole 635 of the hub size 8 presentation. -/
def goal635 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr79
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr66 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 635 of the hub size 8 presentation. -/
def hole635 : Script :=
  (.hubcap (.one 2 2 (.one 6 2 (.two 0 1 6 (.two 3 4 5 (.two 5 7 5 .nil))))))

theorem hole635_ok :
    checkScript theRedpart theDruleFork [] c2holes goal635.1 goal635.2.1 goal635.2.2 hole635 =
      true := by
  decide +kernel

/-- Goal of hole 636 of the hub size 8 presentation. -/
def goal636 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr66 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 636 of the hub size 8 presentation. -/
def hole636 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 5 3 (.one 6 2 (.one 7
    2 (.two 3 4 6 .nil)))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 1 0 (.one 2
    4 (.one 5 3 (.one 6 2 (.one 7 2 (.two 3 4 5 .nil)))))))) (.split .spoke 3 6 false false
    (.hubcap (.one 0 4 (.one 3 4 (.one 6 2 (.one 7 2 (.two 1 2 3 (.two 4 5 5 .nil))))))) (.hubcap
    (.one 0 4 (.one 5 3 (.one 6 2 (.one 7 2 (.two 1 2 4 (.two 3 4 5 .nil))))))))))

theorem hole636_ok :
    checkScript theRedpart theDruleFork [] c2holes goal636.1 goal636.2.1 goal636.2.2 hole636 =
      true := by
  decide +kernel

/-- Goal of hole 637 of the hub size 8 presentation. -/
def goal637 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69
    .nil)))))))), (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr77 .pr56 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr66 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 637 of the hub size 8 presentation. -/
def hole637 : Script :=
  (.hubcap (.one 6 2 (.two 0 1 5 (.two 5 7 5 (.two 2 3 5 (.two 2 4 7 (.two 3 4 5 .nil)))))))

theorem hole637_ok :
    checkScript theRedpart theDruleFork [] c2holes goal637.1 goal637.2.1 goal637.2.2 hole637 =
      true := by
  decide +kernel

/-- Goal of hole 638 of the hub size 8 presentation. -/
def goal638 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69
    .nil)))))))), (.cons .pr66 .pr69 (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr66 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 638 of the hub size 8 presentation. -/
def hole638 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 1 (.one 1 4 (.one 2 2 (.one 5 3 (.one 6 2 (.one 7
    2 (.two 3 4 6 .nil)))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 3 4 (.one 6
    2 (.one 7 2 (.two 1 2 4 (.two 4 5 5 .nil))))))) (.hubcap (.one 2 3 (.one 5 3 (.one 6 2 (.one 7
    2 (.two 0 1 5 (.two 3 4 5 .nil)))))))))

theorem hole638_ok :
    checkScript theRedpart theDruleFork [] c2holes goal638.1 goal638.2.1 goal638.2.2 hole638 =
      true := by
  decide +kernel

/-- Goal of hole 639 of the hub size 8 presentation. -/
def goal639 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69
    .nil)))))))), (.cons .pr66 .pr55 (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr66 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 639 of the hub size 8 presentation. -/
def hole639 : Script :=
  (.split .fan1 0 5 true false .reducible (.split .spoke 3 6 false false (.hubcap (.one 2 2 (.one 5
    2 (.one 6 2 (.one 7 3 (.two 0 1 6 (.two 3 4 5 .nil))))))) (.split .spoke 1 6 false false
    (.hubcap (.one 0 2 (.one 1 4 (.one 2 2 (.one 5 2 (.one 6 2 (.one 7 3 (.two 3 4 5 .nil))))))))
    (.hubcap (.one 2 3 (.one 5 2 (.one 6 2 (.one 7 3 (.two 0 1 5 (.two 3 4 5 .nil))))))))))

theorem hole639_ok :
    checkScript theRedpart theDruleFork [] c2holes goal639.1 goal639.2.1 goal639.2.2 hole639 =
      true := by
  decide +kernel

/-- Goal of hole 640 of the hub size 8 presentation. -/
def goal640 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr66 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr55 .pr59 (.cons .pr77 .pr79 (.cons .pr55 .pr66 .nil)))))))))

/-- Hole 640 of the hub size 8 presentation. -/
def hole640 : Script :=
  (.similar 0 3 true)

theorem hole640_ok :
    checkScript theRedpart theDruleFork [] c2holes goal640.1 goal640.2.1 goal640.2.2 hole640 =
      true := by
  decide +kernel

/-- Goal of hole 641 of the hub size 8 presentation. -/
def goal641 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr69 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr56
    (.cons .pr55 .pr59 (.cons .pr77 .pr79 (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 641 of the hub size 8 presentation. -/
def hole641 : Script :=
  (.hubcap (.one 2 2 (.one 3 4 (.one 6 0 (.one 7 3 (.two 0 1 6 (.two 4 5 5 .nil)))))))

theorem hole641_ok :
    checkScript theRedpart theDruleFork [] c2holes goal641.1 goal641.2.1 goal641.2.2 hole641 =
      true := by
  decide +kernel

/-- Goal of hole 642 of the hub size 8 presentation. -/
def goal642 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr69 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr56
    (.cons .pr55 .pr59 (.cons .pr77 .pr79 (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 642 of the hub size 8 presentation. -/
def hole642 : Script :=
  (.hubcap (.one 0 4 (.one 5 2 (.one 6 0 (.one 7 3 (.two 1 2 6 (.two 3 4 5 .nil)))))))

theorem hole642_ok :
    checkScript theRedpart theDruleFork [] c2holes goal642.1 goal642.2.1 goal642.2.2 hole642 =
      true := by
  decide +kernel

/-- Goal of hole 643 of the hub size 8 presentation. -/
def goal643 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr69 .nil)))))))),
    (.cons .pr77 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56
    (.cons .pr55 .pr59 (.cons .pr77 .pr79 (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 643 of the hub size 8 presentation. -/
def hole643 : Script :=
  (.hubcap (.one 0 4 (.one 5 3 (.one 6 0 (.one 7 2 (.two 1 2 4 (.two 3 4 6 .nil)))))))

theorem hole643_ok :
    checkScript theRedpart theDruleFork [] c2holes goal643.1 goal643.2.1 goal643.2.2 hole643 =
      true := by
  decide +kernel

/-- Goal of hole 644 of the hub size 8 presentation. -/
def goal644 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr69 .nil)))))))),
    (.cons .pr66 .pr59 (.cons .pr77 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56
    (.cons .pr55 .pr59 (.cons .pr77 .pr79 (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 644 of the hub size 8 presentation. -/
def hole644 : Script :=
  (.hubcap (.one 0 2 (.one 1 4 (.one 2 2 (.one 5 3 (.one 6 0 (.one 7 3 (.two 3 4 6 .nil))))))))

theorem hole644_ok :
    checkScript theRedpart theDruleFork [] c2holes goal644.1 goal644.2.1 goal644.2.2 hole644 =
      true := by
  decide +kernel

/-- Goal of hole 645 of the hub size 8 presentation. -/
def goal645 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr69 .nil)))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56
    (.cons .pr55 .pr59 (.cons .pr77 .pr79 (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 645 of the hub size 8 presentation. -/
def hole645 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 3 (.one 5 3 (.one 6 0 (.one 7 3 (.two 3 4 5 .nil))))))))

theorem hole645_ok :
    checkScript theRedpart theDruleFork [] c2holes goal645.1 goal645.2.1 goal645.2.2 hole645 =
      true := by
  decide +kernel

/-- Goal of hole 646 of the hub size 8 presentation. -/
def goal646 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr66 (.cons .pr55 .pr69 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr69 .nil)))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56
    (.cons .pr55 .pr59 (.cons .pr77 .pr79 (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 646 of the hub size 8 presentation. -/
def hole646 : Script :=
  (.split .hat 1 5 false false (.hubcap (.one 5 3 (.one 6 0 (.one 7 3 (.two 0 4 7 (.two 1 2 5 (.two
    1 3 5 (.two 2 3 5 .nil)))))))) (.hubcap (.one 0 4 (.one 1 3 (.one 2 2 (.one 5 3 (.one 6 0 (.one
    7 3 (.two 3 4 5 .nil)))))))))

theorem hole646_ok :
    checkScript theRedpart theDruleFork [] c2holes goal646.1 goal646.2.1 goal646.2.2 hole646 =
      true := by
  decide +kernel

/-- Goal of hole 647 of the hub size 8 presentation. -/
def goal647 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr79
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 647 of the hub size 8 presentation. -/
def hole647 : Script :=
  (.hubcap (.one 6 3 (.two 3 4 5 (.two 5 7 5 (.two 0 1 6 (.two 0 2 5 (.two 1 2 4 .nil)))))))

theorem hole647_ok :
    checkScript theRedpart theDruleFork [] c2holes goal647.1 goal647.2.1 goal647.2.2 hole647 =
      true := by
  decide +kernel

/-- Goal of hole 648 of the hub size 8 presentation. -/
def goal648 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr79 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 648 of the hub size 8 presentation. -/
def hole648 : Script :=
  (.hubcap (.one 4 2 (.one 6 3 (.two 0 1 6 (.two 2 3 4 (.two 5 7 5 .nil))))))

theorem hole648_ok :
    checkScript theRedpart theDruleFork [] c2holes goal648.1 goal648.2.1 goal648.2.2 hole648 =
      true := by
  decide +kernel

/-- Goal of hole 649 of the hub size 8 presentation. -/
def goal649 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 649 of the hub size 8 presentation. -/
def hole649 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 1 0 (.one 5 3 (.one 6 3 (.one 7 2 (.two 0 2 7 (.two
    3 4 5 .nil))))))) (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 6
    3 (.two 3 4 5 (.two 5 7 5 .nil))))))) (.split .hat 1 5 true false .reducible (.split .spoke 3 6
    false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 3 (.one 6 3 (.two 5 7 5
    .nil)))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 3 0 (.one 5 2
    (.one 6 3 (.one 7 3 (.two 2 4 7 .nil)))))))) (.split .hat 1 6 false false (.hubcap (.one 0 3
    (.one 1 0 (.one 2 3 (.one 3 2 (.one 4 4 (.one 6 3 (.two 5 7 5 .nil)))))))) (.split .hat 2 5
    false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 6 3 (.two 3 4 5 (.two 5 7 5
    .nil))))))) (.split .hat 3 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 6 3 (.two
    3 4 5 (.two 5 7 5 .nil))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 3 (.one 6 3 (.two 3 4 4
    (.two 5 7 5 .nil)))))))))))))))

theorem hole649_ok :
    checkScript theRedpart theDruleFork [] c2holes goal649.1 goal649.2.1 goal649.2.2 hole649 =
      true := by
  decide +kernel

/-- Goal of hole 650 of the hub size 8 presentation. -/
def goal650 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 650 of the hub size 8 presentation. -/
def hole650 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 2 2 (.one 5 3 (.one 6 3 (.one 7 2 (.two 0 1 4 (.two
    3 4 6 .nil))))))) (.split .spoke 3 6 false false (.hubcap (.one 6 3 (.one 7 2 (.two 0 2 5 (.two
    1 3 5 (.two 4 5 5 .nil)))))) (.split .spoke 4 6 false false (.hubcap (.one 0 4 (.one 5 2 (.one
    6 3 (.one 7 2 (.two 1 2 4 (.two 3 4 5 .nil))))))) (.split .hat 1 6 false false (.hubcap (.one 0
    2 (.one 5 3 (.one 6 3 (.one 7 2 (.two 1 2 4 (.two 3 4 6 .nil))))))) (.split .hat 2 6 false
    false (.hubcap (.one 0 4 (.one 1 0 (.one 2 2 (.one 5 3 (.one 6 3 (.one 7 2 (.two 3 4 6
    .nil)))))))) (.split .hat 2 5 true false (.hubcap (.one 0 3 (.one 5 3 (.one 6 3 (.one 7 2 (.two
    1 2 4 (.two 3 4 5 .nil))))))) (.split .fan1 2 5 true false .reducible (.hubcap (.one 0 4 (.one
    5 3 (.one 6 3 (.one 7 2 (.two 1 2 3 (.two 3 4 5 .nil))))))))))))))

theorem hole650_ok :
    checkScript theRedpart theDruleFork [] c2holes goal650.1 goal650.2.1 goal650.2.2 hole650 =
      true := by
  decide +kernel

/-- Goal of hole 651 of the hub size 8 presentation. -/
def goal651 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr69 (.cons .pr56 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 651 of the hub size 8 presentation. -/
def hole651 : Script :=
  (.hubcap (.one 0 2 (.one 5 3 (.one 6 3 (.one 7 2 (.two 1 2 4 (.two 3 4 6 .nil)))))))

theorem hole651_ok :
    checkScript theRedpart theDruleFork [] c2holes goal651.1 goal651.2.1 goal651.2.2 hole651 =
      true := by
  decide +kernel

/-- Goal of hole 652 of the hub size 8 presentation. -/
def goal652 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 652 of the hub size 8 presentation. -/
def hole652 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2 0 (.one 3 4 (.one 6 3 (.one 7
    2 (.two 4 5 5 .nil)))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2
    2 (.one 5 2 (.one 6 3 (.one 7 2 (.two 3 4 5 .nil)))))))) (.split .hat 1 6 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 2 (.one 5 3 (.one 6 3 (.one 7 2 (.two 3 4 6 .nil)))))))) (.split
    .hat 2 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 5 3 (.one 6 3 (.one 7 2 (.two
    3 4 6 .nil)))))))) (.split .hat 3 5 false false (.hubcap (.one 4 4 (.one 5 3 (.one 6 3 (.one 7
    2 (.two 0 1 5 (.two 2 3 3 .nil))))))) (.split .hat 1 5 true false (.hubcap (.one 2 1 (.one 5 3
    (.one 6 3 (.one 7 2 (.two 0 1 5 (.two 3 4 6 .nil))))))) (.split .hat 2 5 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 2 (.one 5 3 (.one 6 3 (.one 7 2 (.two 3 4 6 .nil)))))))) (.hubcap
    (.one 2 2 (.one 5 3 (.one 6 3 (.one 7 2 (.two 0 1 5 (.two 3 4 5 .nil))))))))))))))

theorem hole652_ok :
    checkScript theRedpart theDruleFork [] c2holes goal652.1 goal652.2.1 goal652.2.2 hole652 =
      true := by
  decide +kernel

/-- Goal of hole 653 of the hub size 8 presentation. -/
def goal653 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons6 .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55
    .nil)))))))), (.cons6 .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 653 of the hub size 8 presentation. -/
def hole653 : Script :=
  .reducible

theorem hole653_ok :
    checkScript theRedpart theDruleFork [] c2holes goal653.1 goal653.2.1 goal653.2.2 hole653 =
      true := by
  decide +kernel

/-- Goal of hole 654 of the hub size 8 presentation. -/
def goal654 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59
    .nil)))))))), (.cons6 .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 654 of the hub size 8 presentation. -/
def hole654 : Script :=
  (.hubcap (.one 0 3 (.one 1 3 (.one 2 1 (.one 5 2 (.one 6 3 (.one 7 3 (.two 3 4 5 .nil))))))))

theorem hole654_ok :
    checkScript theRedpart theDruleFork [] c2holes goal654.1 goal654.2.1 goal654.2.2 hole654 =
      true := by
  decide +kernel

/-- Goal of hole 655 of the hub size 8 presentation. -/
def goal655 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59
    .nil)))))))), (.cons6 .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 655 of the hub size 8 presentation. -/
def hole655 : Script :=
  (.split .spoke 1 6 true false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 5 2 (.one 6 3 (.one 7
    3 (.two 3 4 5 .nil)))))))) (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2
    (.one 5 2 (.one 6 3 (.one 7 3 (.two 3 4 5 .nil)))))))) (.split .fan1 0 6 true false .reducible
    (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 5 2 (.one 6 3 (.one 7
    3 (.two 3 4 5 .nil)))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 3 (.one 4
    4 (.one 5 2 (.one 6 3 (.one 7 3 (.two 2 3 2 .nil)))))))) (.split .hat 5 5 true false .reducible
    (.split .hat 3 5 false false (.hubcap (.one 0 3 (.one 1 3 (.one 4 3 (.one 5 2 (.one 6 3 (.one 7
    3 (.two 2 3 3 .nil)))))))) (.hubcap (.one 0 3 (.one 1 3 (.one 2 1 (.one 3 3 (.one 4 2 (.one 5 2
    (.one 6 3 (.one 7 3 .nil))))))))))))))))

theorem hole655_ok :
    checkScript theRedpart theDruleFork [] c2holes goal655.1 goal655.2.1 goal655.2.2 hole655 =
      true := by
  decide +kernel

/-- Goal of hole 656 of the hub size 8 presentation. -/
def goal656 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 656 of the hub size 8 presentation. -/
def hole656 : Script :=
  (.similar 0 3 true)

theorem hole656_ok :
    checkScript theRedpart theDruleFork [] c2holes goal656.1 goal656.2.1 goal656.2.2 hole656 =
      true := by
  decide +kernel

/-- Goal of hole 657 of the hub size 8 presentation. -/
def goal657 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr79 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 657 of the hub size 8 presentation. -/
def hole657 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 6 4 (.two 5 7 5 (.two 2 3 5 (.two 2 4 7 (.two 3 4 5
    .nil))))))))

theorem hole657_ok :
    checkScript theRedpart theDruleFork [] c2holes goal657.1 goal657.2.1 goal657.2.2 hole657 =
      true := by
  decide +kernel

/-- Goal of hole 658 of the hub size 8 presentation. -/
def goal658 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr79
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 658 of the hub size 8 presentation. -/
def hole658 : Script :=
  (.hubcap (.one 3 0 (.one 4 3 (.one 6 4 (.two 5 7 5 (.two 0 1 5 (.two 0 2 7 (.two 1 2 5
    .nil))))))))

theorem hole658_ok :
    checkScript theRedpart theDruleFork [] c2holes goal658.1 goal658.2.1 goal658.2.2 hole658 =
      true := by
  decide +kernel

/-- Goal of hole 659 of the hub size 8 presentation. -/
def goal659 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr55 .pr79 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 659 of the hub size 8 presentation. -/
def hole659 : Script :=
  (.hubcap (.one 5 2 (.one 6 4 (.two 0 7 6 (.two 1 2 5 (.two 3 4 3 .nil))))))

theorem hole659_ok :
    checkScript theRedpart theDruleFork [] c2holes goal659.1 goal659.2.1 goal659.2.2 hole659 =
      true := by
  decide +kernel

/-- Goal of hole 660 of the hub size 8 presentation. -/
def goal660 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr55 .pr56 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 660 of the hub size 8 presentation. -/
def hole660 : Script :=
  (.hubcap (.one 6 4 (.one 7 2 (.two 0 1 3 (.two 2 3 5 (.two 4 5 6 .nil))))))

theorem hole660_ok :
    checkScript theRedpart theDruleFork [] c2holes goal660.1 goal660.2.1 goal660.2.2 hole660 =
      true := by
  decide +kernel

/-- Goal of hole 661 of the hub size 8 presentation. -/
def goal661 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr77 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr56 (.cons .pr55 .pr56 (.cons7 .pr55 .pr55 .pr59 (.cons .pr55 .pr55
    .nil)))))))), (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr77 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr56 (.cons .pr55 .pr56 (.cons7 .pr55 .pr55 .pr59 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 661 of the hub size 8 presentation. -/
def hole661 : Script :=
  (.split .hat 0 5 true false .reducible (.split .fan2 6 6 true false .reducible (.split .spoke 0 6
    false false (.hubcap (.one 0 3 (.one 1 0 (.one 6 4 (.one 7 2 (.two 2 3 5 (.two 4 5 6
    .nil))))))) (.split .fan1 0 5 true false .reducible (.split .spoke 1 6 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 2 (.one 6 4 (.one 7 2 (.two 4 5 6 .nil)))))))) (.hubcap
    (.one 6 4 (.one 7 2 (.two 0 1 3 (.two 2 3 5 (.two 4 5 6 .nil)))))))))))

theorem hole661_ok :
    checkScript theRedpart theDruleFork [] c2holes goal661.1 goal661.2.1 goal661.2.2 hole661 =
      true := by
  decide +kernel

/-- Goal of hole 662 of the hub size 8 presentation. -/
def goal662 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr55 .pr56 (.cons7 .pr55 .pr69 .pr59 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 662 of the hub size 8 presentation. -/
def hole662 : Script :=
  (.split .hat 0 5 false false (.hubcap (.one 7 2 (.two 0 1 4 (.two 2 3 5 (.two 4 5 6 (.two 4 6 7
    (.two 5 6 6 .nil))))))) (.split .spoke 0 6 false true (.split .spoke 1 6 false false (.hubcap
    (.one 0 3 (.one 1 0 (.one 2 2 (.one 3 2 (.one 4 4 (.one 5 3 (.one 6 4 (.one 7 2 .nil)))))))))
    (.split .spoke 3 6 false false (.hubcap (.one 0 4 (.one 1 0 (.one 2 2 (.one 3 2 (.one 4 3 (.one
    5 3 (.one 6 4 (.one 7 2 .nil))))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 4 (.one 1
    0 (.one 2 4 (.one 3 0 (.one 4 4 (.one 5 2 (.one 6 4 (.one 7 2 .nil))))))))) (.split .hat 4 5
    true false .reducible (.split .fan1 3 5 true false .reducible (.split .fan1 4 5 true false
    .reducible (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 1 0 (.one 4 3 (.one 5 3 (.one
    6 4 (.one 7 2 (.two 2 3 5 .nil)))))))) (.split .hat 2 6 false false (.hubcap (.one 0 4 (.one 1
    0 (.one 2 2 (.one 3 2 (.one 4 3 (.one 5 3 (.one 6 4 (.one 7 2 .nil))))))))) (.split .hat 2 5
    true false (.hubcap (.one 0 3 (.one 1 0 (.one 2 3 (.one 3 2 (.one 4 3 (.one 5 3 (.one 6 4 (.one
    7 2 .nil))))))))) (.split .hat 3 5 false false (.hubcap (.one 0 4 (.one 1 0 (.one 2 2 (.one 3 2
    (.one 4 3 (.one 5 3 (.one 6 4 (.one 7 2 .nil))))))))) (.split .hat 5 5 false false (.hubcap
    (.one 0 4 (.one 1 0 (.one 2 4 (.one 3 1 (.one 4 3 (.one 5 2 (.one 6 4 (.one 7 2 .nil)))))))))
    (.hubcap (.one 0 4 (.one 1 0 (.one 4 3 (.one 5 3 (.one 6 4 (.one 7 2 (.two 2 3 4
    .nil))))))))))))))))))) (.split .spoke 4 6 false false (.similar 0 3 true) (.split .hat 5 5
    true false .reducible (.split .fan1 0 5 true false .reducible (.split .fan1 4 5 true false
    .reducible (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 5 2
    (.one 6 4 (.one 7 3 (.two 3 4 4 .nil)))))))) (.split .hat 1 5 true false .reducible (.split
    .fan1 1 5 true false .reducible (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 2
    (.one 2 2 (.one 3 2 (.one 4 2 (.one 5 2 (.one 6 4 (.one 7 3 .nil))))))))) (.hubcap (.one 0 3
    (.one 1 2 (.one 2 3 (.one 5 2 (.one 6 4 (.one 7 3 (.two 3 4 3 .nil))))))))))))))))))

theorem hole662_ok :
    checkScript theRedpart theDruleFork [] c2holes goal662.1 goal662.2.1 goal662.2.2 hole662 =
      true := by
  decide +kernel

/-- The goals of the holes of part 16. -/
def part16Holes : List ScriptGoal :=
  [goal628, goal629, goal630, goal631, goal632, goal633, goal634, goal635, goal636, goal637,
    goal638, goal639, goal640, goal641, goal642, goal643, goal644, goal645, goal646, goal647,
    goal648, goal649, goal650, goal651, goal652, goal653, goal654, goal655, goal656, goal657,
    goal658, goal659, goal660, goal661, goal662]

theorem part16Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part16Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole628_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole629_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole630_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole631_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole632_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole633_ok, ?_⟩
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
