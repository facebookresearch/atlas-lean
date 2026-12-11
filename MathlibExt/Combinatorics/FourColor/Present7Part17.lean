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
# Presentation for hub size 7, part 17

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 568 of the hub size 7 presentation. -/
def goal568 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr56
    .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr66 .pr69 (.cons .pr67 .pr59 (.cons .pr66 .pr69 (.cons .pr67 .pr79 (.cons .pr67 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 568 of the hub size 7 presentation. -/
def hole568 : Script :=
  (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 3 0 (.two 1 2 4 (.two 4 5 1 (.two 4 6 4
    (.two 5 6 4 .nil))))))) (.split .hat 6 6 false false (.hubcap (.one 0 3 (.one 3 0 (.one 6 2
    (.two 1 2 4 (.two 4 5 1 .nil)))))) (.split .hat 0 5 false false (.split .spoke 2 6 false false
    (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 0 (.one 4 1 (.two 5 6 4 .nil))))))) (.split
    .spoke 4 6 true false (.hubcap (.one 0 2 (.one 3 0 (.one 4 0 (.two 1 2 4 (.two 5 6 4 .nil))))))
    (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 0 (.one 4 0 (.one
    5 2 (.one 6 1 .nil)))))))) (.hubcap (.one 0 2 (.one 3 0 (.one 4 0 (.two 1 2 4 (.two 5 6 4
    .nil))))))))) (.split .fan1 6 5 true false .reducible (.split .spoke 5 6 false false (.hubcap
    (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 0 (.one 4 0 (.one 5 2 (.one 6 2 .nil)))))))) (.split
    .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 0 (.two 5 6 5
    .nil))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 0 (.two 5 6 5
    .nil)))))))))))))

theorem hole568_ok :
    checkScript theRedpart theDruleFork [] c2holes goal568.1 goal568.2.1 goal568.2.2 hole568 =
      true := by
  decide +kernel

/-- Goal of hole 569 of the hub size 7 presentation. -/
def goal569 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons
    .pr77 .pr69 (.cons .pr67 .pr79 (.cons .pr68 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 569 of the hub size 7 presentation. -/
def hole569 : Script :=
  (.split .spoke 5 7 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 0 (.one 4 0 (.one 5
    1 (.one 6 2 .nil)))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 3 0 (.one 4 1
    (.two 1 2 3 (.two 5 6 4 .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 1 2
    (.one 3 0 (.one 4 0 (.one 5 2 (.two 2 6 3 .nil))))))) (.split .spoke 4 6 false false (.hubcap
    (.one 3 0 (.two 0 2 4 (.two 1 4 1 (.two 5 6 5 .nil))))) (.split .hat 0 5 false false (.similar
    0 6 true) (.split .fan1 6 5 true false .reducible (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one
    3 0 (.one 4 0 (.two 5 6 5 .nil)))))))))))))

theorem hole569_ok :
    checkScript theRedpart theDruleFork [] c2holes goal569.1 goal569.2.1 goal569.2.2 hole569 =
      true := by
  decide +kernel

/-- Goal of hole 570 of the hub size 7 presentation. -/
def goal570 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons
    .pr77 .pr69 (.cons .pr67 .pr79 (.cons .pr68 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 570 of the hub size 7 presentation. -/
def hole570 : Script :=
  (.split .spoke 5 7 false false (.hubcap (.one 0 3 (.one 1 3 (.one 3 0 (.one 4 0 (.one 5 1 (.two 2
    6 3 .nil))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 3 0 (.two 1 2 4 (.two 4
    5 1 (.two 4 6 4 (.two 5 6 4 .nil))))))) (.split .spoke 5 6 false false (.hubcap (.one 3 0 (.one
    4 0 (.one 5 2 (.two 0 1 5 (.two 2 6 3 .nil)))))) (.split .spoke 4 6 false false (.split .hat 1
    6 true false (.hubcap (.one 2 1 (.one 3 0 (.one 4 0 (.two 0 1 5 (.two 5 6 4 .nil)))))) (.split
    .hat 2 5 false false (.hubcap (.one 0 3 (.one 3 0 (.one 4 0 (.two 1 2 2 (.two 5 6 5 .nil))))))
    (.hubcap (.one 0 2 (.one 3 0 (.one 4 0 (.two 1 2 4 (.two 5 6 4 .nil)))))))) (.split .hat 0 5
    false false (.similar 0 6 true) (.split .hat 2 5 true false .reducible (.split .fan1 6 5 true
    false .reducible (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 0 (.two 5 6 5
    .nil))))))))))))))

theorem hole570_ok :
    checkScript theRedpart theDruleFork [] c2holes goal570.1 goal570.2.1 goal570.2.2 hole570 =
      true := by
  decide +kernel

/-- Goal of hole 571 of the hub size 7 presentation. -/
def goal571 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr89 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr56 (.cons .pr68 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 571 of the hub size 7 presentation. -/
def hole571 : Script :=
  (.similar 1 6 true)

theorem hole571_ok :
    checkScript theRedpart theDruleFork [] c2holes goal571.1 goal571.2.1 goal571.2.2 hole571 =
      true := by
  decide +kernel

/-- Goal of hole 572 of the hub size 7 presentation. -/
def goal572 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55
    (.cons .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr56 (.cons .pr66 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 572 of the hub size 7 presentation. -/
def hole572 : Script :=
  (.split .spoke 2 7 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 0 (.two 3 4 2 (.two 5 6 5
    .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 4 2 (.two 2 3 2
    (.two 5 6 4 .nil)))))) (.hubcap (.one 0 3 (.one 1 0 (.two 5 6 5 (.two 2 3 2 (.two 2 4 1 (.two 3
    4 2 .nil)))))))))

theorem hole572_ok :
    checkScript theRedpart theDruleFork [] c2holes goal572.1 goal572.2.1 goal572.2.2 hole572 =
      true := by
  decide +kernel

/-- Goal of hole 573 of the hub size 7 presentation. -/
def goal573 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55
    (.cons .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr56 (.cons .pr78 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 573 of the hub size 7 presentation. -/
def hole573 : Script :=
  (.split .spoke 2 7 false false (.hubcap (.one 1 0 (.one 2 0 (.two 0 6 5 (.two 3 4 3 (.two 3 5 4
    (.two 4 5 4 .nil))))))) (.split .spoke 3 6 false false (.split .spoke 2 6 false false (.hubcap
    (.one 0 3 (.one 1 0 (.one 2 0 (.one 3 2 (.one 4 0 (.two 5 6 5 .nil))))))) (.split .spoke 4 6
    false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 0 (.one 3 1 (.one 4 0 (.one 5 3 (.one 6 3
    .nil)))))))) (.split .spoke 5 7 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 0 (.one 3 4
    (.one 4 0 (.one 5 0 (.one 6 2 .nil)))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2
    (.one 1 0 (.one 2 0 (.one 3 4 (.one 4 0 (.one 5 1 (.one 6 3 .nil)))))))) (.hubcap (.one 0 3
    (.one 1 0 (.one 2 0 (.one 4 0 (.one 6 2 (.two 3 5 5 .nil))))))))))) (.split .spoke 6 6 false
    false (.hubcap (.one 0 2 (.one 1 0 (.one 4 2 (.two 2 3 3 (.two 5 6 3 .nil)))))) (.split .fan1 6
    5 true false .reducible (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 1
    (.one 6 2 (.two 3 4 3 (.two 3 5 3 (.two 4 5 3 .nil)))))))) (.split .spoke 4 6 false false
    (.hubcap (.one 0 3 (.one 1 0 (.one 6 2 (.two 2 3 2 (.two 4 5 3 .nil)))))) (.hubcap (.one 0 3
    (.one 1 0 (.one 6 2 (.two 2 3 3 (.two 4 5 2 .nil))))))))))))

theorem hole573_ok :
    checkScript theRedpart theDruleFork [] c2holes goal573.1 goal573.2.1 goal573.2.2 hole573 =
      true := by
  decide +kernel

/-- Goal of hole 574 of the hub size 7 presentation. -/
def goal574 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr67 .pr69 (.cons .pr77 .pr56 (.cons .pr68 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 574 of the hub size 7 presentation. -/
def hole574 : Script :=
  (.split .spoke 5 7 false false (.hubcap (.one 0 3 (.one 1 2 (.one 3 0 (.one 5 1 (.one 6 2 (.two 2
    4 2 .nil))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 0
    (.one 5 0 (.two 4 6 5 .nil))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 1 2
    (.one 3 0 (.two 2 6 2 (.two 4 5 3 .nil)))))) (.hubcap (.one 3 0 (.two 0 2 3 (.two 1 4 2 (.two 5
    6 5 .nil))))))))

theorem hole574_ok :
    checkScript theRedpart theDruleFork [] c2holes goal574.1 goal574.2.1 goal574.2.2 hole574 =
      true := by
  decide +kernel

/-- Goal of hole 575 of the hub size 7 presentation. -/
def goal575 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr67 .pr69 (.cons .pr66 .pr56 (.cons .pr88 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 575 of the hub size 7 presentation. -/
def hole575 : Script :=
  (.hubcap (.one 1 2 (.one 5 0 (.one 6 2 (.two 0 2 3 (.two 3 4 3 .nil))))))

theorem hole575_ok :
    checkScript theRedpart theDruleFork [] c2holes goal575.1 goal575.2.1 goal575.2.2 hole575 =
      true := by
  decide +kernel

/-- Goal of hole 576 of the hub size 7 presentation. -/
def goal576 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr77 .pr69 (.cons .pr89 .pr59 (.cons .pr67 .pr69 (.cons .pr66 .pr56 (.cons .pr67 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 576 of the hub size 7 presentation. -/
def hole576 : Script :=
  (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 0 (.two 3 4 3 (.two 5 6 4
    .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 0 (.one 6 2
    (.two 3 4 3 (.two 3 5 3 (.two 4 5 3 .nil)))))))) (.hubcap (.one 0 3 (.one 1 1 (.one 2 0 (.one 3
    1 (.one 4 0 (.two 5 6 5 .nil)))))))))

theorem hole576_ok :
    checkScript theRedpart theDruleFork [] c2holes goal576.1 goal576.2.1 goal576.2.2 hole576 =
      true := by
  decide +kernel

/-- Goal of hole 577 of the hub size 7 presentation. -/
def goal577 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr66 .pr69 (.cons .pr89 .pr59 (.cons .pr67 .pr69 (.cons .pr66 .pr56 (.cons .pr67 .pr69
    (.cons .pr67 .pr79 .nil))))))))

/-- Hole 577 of the hub size 7 presentation. -/
def hole577 : Script :=
  (.hubcap (.one 1 2 (.two 0 2 2 (.two 3 4 3 (.two 5 6 3 .nil)))))

theorem hole577_ok :
    checkScript theRedpart theDruleFork [] c2holes goal577.1 goal577.2.1 goal577.2.2 hole577 =
      true := by
  decide +kernel

/-- Goal of hole 578 of the hub size 7 presentation. -/
def goal578 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr66 .pr69 (.cons .pr89 .pr59 (.cons .pr67 .pr69 (.cons .pr66 .pr56 (.cons .pr67 .pr69
    (.cons .pr67 .pr56 .nil))))))))

/-- Hole 578 of the hub size 7 presentation. -/
def hole578 : Script :=
  (.split .hat 0 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 0 (.two 3 4 3 (.two 5 6 4
    .nil)))))) (.split .spoke 5 6 true false (.split .spoke 3 6 false false (.hubcap (.one 1 2
    (.one 3 1 (.two 0 2 2 (.two 4 5 2 (.two 4 6 4 (.two 5 6 5 .nil))))))) (.hubcap (.one 0 3 (.one
    1 2 (.one 2 (-1) (.two 3 6 4 (.two 4 5 2 .nil))))))) (.split .spoke 6 6 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 0 (.two 3 4 3 (.two 5 6 3 .nil)))))) (.hubcap (.one 0 3 (.one 1 2
    (.one 2 (-1) (.one 3 2 (.one 6 2 (.two 4 5 2 .nil))))))))))

theorem hole578_ok :
    checkScript theRedpart theDruleFork [] c2holes goal578.1 goal578.2.1 goal578.2.2 hole578 =
      true := by
  decide +kernel

/-- Goal of hole 579 of the hub size 7 presentation. -/
def goal579 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons
    .pr67 .pr69 (.cons .pr67 .pr56 (.cons .pr88 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 579 of the hub size 7 presentation. -/
def hole579 : Script :=
  (.split .hat 0 5 false false (.similar 0 6 true) (.split .spoke 6 6 false false (.split .spoke 3
    6 false false (.hubcap (.one 0 2 (.one 4 0 (.one 5 0 (.two 1 6 4 (.two 2 3 4 .nil)))))) (.split
    .spoke 1 6 false false (.hubcap (.one 0 2 (.one 5 0 (.one 6 2 (.two 1 2 3 (.two 3 4 3
    .nil)))))) (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 5 0 (.two 2 6 3
    (.two 3 4 3 .nil)))))) (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 0 (.one 4 1 (.one 5 0
    (.one 6 2 .nil))))))))))) (.split .fan1 6 5 true false .reducible (.split .spoke 1 6 false
    false (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 5 0 (.one 6 2
    (.two 3 4 3 .nil))))))) (.split .hat 2 5 true false .reducible (.split .spoke 3 6 false false
    (.hubcap (.one 0 3 (.one 1 1 (.one 2 0 (.one 3 4 (.one 4 0 (.one 5 0 (.one 6 2 .nil))))))))
    (.hubcap (.one 0 3 (.one 5 0 (.one 6 2 (.two 1 2 2 (.two 3 4 3 .nil))))))))) (.split .spoke 2 6
    false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 5 0 (.one 6 2 (.two 3 4 3 .nil)))))))
    (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 2 (.one 4 1 (.one 5 0 (.one 6 2
    .nil)))))))))))))

theorem hole579_ok :
    checkScript theRedpart theDruleFork [] c2holes goal579.1 goal579.2.1 goal579.2.2 hole579 =
      true := by
  decide +kernel

/-- Goal of hole 580 of the hub size 7 presentation. -/
def goal580 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr69 (.cons
    .pr67 .pr69 (.cons .pr77 .pr56 (.cons .pr67 .pr69 (.cons .pr77 .pr69 .nil))))))))

/-- Hole 580 of the hub size 7 presentation. -/
def hole580 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 5 0 (.two 2 3 2 (.two 4 6 5
    .nil)))))) (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 0
    (.one 5 0 (.two 4 6 5 .nil))))))) (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 1 (.one 5 0
    (.two 4 6 4 .nil)))))))))

theorem hole580_ok :
    checkScript theRedpart theDruleFork [] c2holes goal580.1 goal580.2.1 goal580.2.2 hole580 =
      true := by
  decide +kernel

/-- Goal of hole 581 of the hub size 7 presentation. -/
def goal581 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr69 (.cons
    .pr67 .pr69 (.cons .pr77 .pr56 (.cons .pr67 .pr69 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 581 of the hub size 7 presentation. -/
def hole581 : Script :=
  (.split .spoke 5 6 true false (.split .spoke 1 6 false false (.hubcap (.one 1 1 (.two 0 4 3 (.two
    2 3 2 (.two 5 6 4 .nil))))) (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 3
    0 (.two 2 5 2 (.two 4 6 3 .nil)))))) (.hubcap (.one 0 3 (.two 1 2 2 (.two 3 4 1 (.two 5 6 4
    .nil))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 4 0 (.one 5 1
    (.one 6 2 (.two 2 3 2 .nil))))))) (.split .hat 4 5 false false (.hubcap (.one 0 3 (.one 4 1
    (.one 5 1 (.two 1 3 2 (.two 2 6 3 .nil)))))) (.split .hat 6 6 false false (.hubcap (.one 0 3
    (.one 1 2 (.one 4 2 (.one 5 (-1) (.one 6 2 (.two 2 3 2 .nil))))))) (.split .hat 0 5 false false
    (.hubcap (.one 0 2 (.one 1 2 (.one 4 2 (.one 5 1 (.one 6 1 (.two 2 3 2 .nil))))))) (.split
    .fan1 6 5 true false .reducible (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 4 2
    (.one 6 2 (.two 1 5 1 (.two 2 3 2 .nil)))))) (.split .spoke 2 6 false false (.hubcap (.one 0 3
    (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 2 (.one 5 1 (.one 6 2 .nil)))))))) (.hubcap (.one 0 3
    (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 1 (.one 5 1 (.one 6 2 .nil))))))))))))))))

theorem hole581_ok :
    checkScript theRedpart theDruleFork [] c2holes goal581.1 goal581.2.1 goal581.2.2 hole581 =
      true := by
  decide +kernel

/-- Goal of hole 582 of the hub size 7 presentation. -/
def goal582 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr67 .pr55 (.cons
    .pr67 .pr69 (.cons .pr77 .pr56 (.cons .pr67 .pr69 (.cons .pr67 .pr69 .nil))))))))

/-- Hole 582 of the hub size 7 presentation. -/
def hole582 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 2 0 (.one 3 0 (.one 4 1 (.two 0 1 5 (.two 5 6 4
    .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 3 0 (.one 5 0 (.two 1 2 3
    (.two 4 6 5 .nil)))))) (.split .spoke 2 6 true false (.hubcap (.one 0 2 (.one 3 0 (.one 4 2
    (.two 1 2 3 (.two 5 6 3 .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 3 0
    (.one 4 2 (.one 5 1 (.one 6 2 (.two 1 2 2 .nil))))))) (.hubcap (.one 0 3 (.one 3 0 (.one 4 1
    (.two 1 2 2 (.two 5 6 4 .nil))))))))))

theorem hole582_ok :
    checkScript theRedpart theDruleFork [] c2holes goal582.1 goal582.2.1 goal582.2.2 hole582 =
      true := by
  decide +kernel

/-- Goal of hole 583 of the hub size 7 presentation. -/
def goal583 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr67 .pr55 (.cons
    .pr67 .pr69 (.cons .pr77 .pr56 (.cons .pr67 .pr69 (.cons .pr67 .pr69 .nil))))))))

/-- Hole 583 of the hub size 7 presentation. -/
def hole583 : Script :=
  (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 5 0 (.two 1 2 4 (.two 3 4 2 (.two 3 6 3
    (.two 4 6 4 .nil))))))) (.split .spoke 2 6 false false (.split .spoke 5 6 false false (.hubcap
    (.one 0 3 (.one 1 2 (.one 3 0 (.one 4 1 (.one 5 1 (.two 2 6 3 .nil))))))) (.hubcap (.one 3 0
    (.two 0 2 4 (.two 1 4 2 (.two 5 6 4 .nil)))))) (.split .hat 0 5 true false .reducible (.split
    .spoke 3 6 false false (.hubcap (.one 0 2 (.one 3 0 (.one 4 1 (.two 1 2 4 (.two 5 6 3
    .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 0
    (.one 4 1 (.one 5 1 (.one 6 1 .nil)))))))) (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 0
    (.one 4 1 (.two 5 6 2 .nil))))))))))))

theorem hole583_ok :
    checkScript theRedpart theDruleFork [] c2holes goal583.1 goal583.2.1 goal583.2.2 hole583 =
      true := by
  decide +kernel

/-- Goal of hole 584 of the hub size 7 presentation. -/
def goal584 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons
    .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr67 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr56 (.cons
    .pr67 .pr69 (.cons .pr67 .pr69 .nil))))))))

/-- Hole 584 of the hub size 7 presentation. -/
def hole584 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 2 0 (.two 0 1 4 (.two 3 6 4 (.two 4 5 2 .nil)))))
    (.split .hat 2 5 true false (.hubcap (.one 0 2 (.one 1 3 (.one 2 0 (.two 3 6 3 (.two 4 5 2
    .nil)))))) (.split .hat 0 5 false false (.similar 0 6 true) (.split .spoke 5 6 true false
    (.hubcap (.one 1 1 (.one 2 0 (.one 3 2 (.two 0 4 3 (.two 5 6 4 .nil)))))) (.split .spoke 6 6
    false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 0 (.one 3 4 (.one 4 0 (.one 5 1 (.one 6 2
    .nil)))))))) (.hubcap (.one 0 3 (.one 2 0 (.one 3 4 (.one 4 0 (.one 6 2 (.two 1 5 1
    .nil))))))))))))

theorem hole584_ok :
    checkScript theRedpart theDruleFork [] c2holes goal584.1 goal584.2.1 goal584.2.2 hole584 =
      true := by
  decide +kernel

/-- Goal of hole 585 of the hub size 7 presentation. -/
def goal585 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr56 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons
    .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr56 (.cons
    .pr67 .pr69 (.cons .pr67 .pr69 .nil))))))))

/-- Hole 585 of the hub size 7 presentation. -/
def hole585 : Script :=
  (.split .hat 1 6 true false (.hubcap (.two 0 2 3 (.two 1 3 3 (.two 4 5 2 (.two 4 6 3 (.two 5 6 4
    .nil)))))) (.split .hat 2 5 false false (.hubcap (.one 3 1 (.two 0 4 3 (.two 1 2 2 (.two 5 6 4
    .nil))))) (.hubcap (.one 0 2 (.one 3 0 (.one 4 1 (.two 1 2 4 (.two 5 6 3 .nil))))))))

theorem hole585_ok :
    checkScript theRedpart theDruleFork [] c2holes goal585.1 goal585.2.1 goal585.2.2 hole585 =
      true := by
  decide +kernel

/-- Goal of hole 586 of the hub size 7 presentation. -/
def goal586 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons
    .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr56 (.cons
    .pr67 .pr69 (.cons .pr67 .pr69 .nil))))))))

/-- Hole 586 of the hub size 7 presentation. -/
def hole586 : Script :=
  (.split .hat 2 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 (-1) (.two 3 6 4 (.two 4 5 2
    .nil)))))) (.split .hat 0 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.two 3 6 3
    (.two 4 5 2 .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.two 1 2 3 (.two 3 6
    4 (.two 4 5 1 .nil))))) (.hubcap (.one 0 3 (.one 1 2 (.one 4 0 (.two 2 3 1 (.two 5 6 4
    .nil)))))))))

theorem hole586_ok :
    checkScript theRedpart theDruleFork [] c2holes goal586.1 goal586.2.1 goal586.2.2 hole586 =
      true := by
  decide +kernel

/-- Goal of hole 587 of the hub size 7 presentation. -/
def goal587 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr69 (.cons6 .pr56 .pr69 (.cons .pr67 .pr69 (.cons .pr77 .pr69 .nil))))))),
    (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr66 .pr69 (.cons6 .pr56 .pr69
    (.cons .pr67 .pr69 (.cons .pr77 .pr69 .nil))))))))

/-- Hole 587 of the hub size 7 presentation. -/
def hole587 : Script :=
  (.split .hat 0 6 false false (.hubcap (.one 0 2 (.one 4 2 (.two 5 6 1 (.two 1 2 4 (.two 1 3 3
    (.two 2 3 4 .nil))))))) (.split .hat 4 5 false false (.split .spoke 1 6 false false (.hubcap
    (.one 0 2 (.two 1 2 3 (.two 3 4 2 (.two 5 6 3 .nil))))) (.hubcap (.one 0 2 (.one 3 0 (.two 1 2
    4 (.two 4 5 2 (.two 4 6 4 (.two 5 6 3 .nil)))))))) (.split .spoke 1 6 false false (.hubcap
    (.one 0 2 (.one 4 2 (.two 5 6 2 (.two 1 2 3 (.two 1 3 3 (.two 2 3 3 .nil))))))) (.split .spoke
    2 6 true false .reducible (.hubcap (.one 0 2 (.one 3 1 (.one 4 2 (.two 1 2 3 (.two 5 6 2
    .nil))))))))))

theorem hole587_ok :
    checkScript theRedpart theDruleFork [] c2holes goal587.1 goal587.2.1 goal587.2.2 hole587 =
      true := by
  decide +kernel

/-- Goal of hole 588 of the hub size 7 presentation. -/
def goal588 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr69 (.cons6 .pr56 .pr69 (.cons .pr67 .pr69 (.cons .pr67 .pr69 .nil))))))),
    (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr66 .pr69 (.cons6 .pr56 .pr69
    (.cons .pr67 .pr69 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 588 of the hub size 7 presentation. -/
def hole588 : Script :=
  (.split .spoke 5 6 false false (.split .hat 0 5 false false (.hubcap (.one 0 2 (.one 6 1 (.two 4
    5 2 (.two 1 2 4 (.two 1 3 3 (.two 2 3 4 .nil))))))) (.split .fan1 6 5 true false .reducible
    (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 6 2 (.two 1 2 2 (.two 3 4 3 (.two 3 5 2
    (.two 4 5 2 .nil))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 0
    (.one 3 1 (.one 6 2 (.two 4 5 2 .nil))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0
    (.one 4 0 (.one 5 1 (.one 6 2 .nil)))))))))))) (.split .hat 4 5 true false .reducible (.split
    .fan1 3 5 true false .reducible (.split .spoke 1 6 false false (.hubcap (.one 4 0 (.two 0 1 5
    (.two 2 3 1 (.two 5 6 4 .nil))))) (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 3 0
    (.one 4 0 (.two 1 2 3 (.two 5 6 4 .nil)))))) (.hubcap (.one 3 0 (.one 4 0 (.two 0 1 5 (.two 2 5
    3 (.two 2 6 4 (.two 5 6 4 .nil))))))))))))

theorem hole588_ok :
    checkScript theRedpart theDruleFork [] c2holes goal588.1 goal588.2.1 goal588.2.2 hole588 =
      true := by
  decide +kernel

/-- Goal of hole 589 of the hub size 7 presentation. -/
def goal589 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59
    (.cons6 .pr69 .pr55 (.cons6 .pr56 .pr55 (.cons .pr67 .pr69 (.cons .pr67 .pr69 .nil))))))),
    (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons6 .pr69 .pr55 (.cons6 .pr56
    .pr55 (.cons .pr67 .pr69 (.cons .pr67 .pr69 .nil))))))))

/-- Hole 589 of the hub size 7 presentation. -/
def hole589 : Script :=
  .reducible

theorem hole589_ok :
    checkScript theRedpart theDruleFork [] c2holes goal589.1 goal589.2.1 goal589.2.2 hole589 =
      true := by
  decide +kernel

/-- Goal of hole 590 of the hub size 7 presentation. -/
def goal590 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons
    .pr55 .pr69 (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons6 .pr69 .pr69 (.cons6 .pr56 .pr55
    (.cons .pr67 .pr69 (.cons .pr67 .pr69 .nil))))))))

/-- Hole 590 of the hub size 7 presentation. -/
def hole590 : Script :=
  (.split .spoke 1 6 true false (.hubcap (.one 0 2 (.one 1 1 (.one 4 1 (.one 5 2 (.one 6 1 (.two 2
    3 3 .nil))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 3 2 (.one 4 1 (.one 5 2
    (.one 6 1 (.two 1 2 2 .nil))))))) (.split .spoke 5 6 true false (.hubcap (.one 0 2 (.one 3 2
    (.one 4 1 (.two 1 2 3 (.two 5 6 2 .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2
    (.one 3 2 (.one 4 1 (.one 5 1 (.one 6 1 (.two 1 2 3 .nil))))))) (.hubcap (.one 0 2 (.one 3 2
    (.one 4 1 (.one 5 1 (.one 6 1 (.two 1 2 3 .nil)))))))))))

theorem hole590_ok :
    checkScript theRedpart theDruleFork [] c2holes goal590.1 goal590.2.1 goal590.2.2 hole590 =
      true := by
  decide +kernel

/-- Goal of hole 591 of the hub size 7 presentation. -/
def goal591 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons
    .pr55 .pr55 (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons6 .pr69 .pr69 (.cons6 .pr56 .pr55
    (.cons .pr67 .pr69 (.cons .pr67 .pr69 .nil))))))))

/-- Hole 591 of the hub size 7 presentation. -/
def hole591 : Script :=
  (.split .spoke 5 6 true false (.hubcap (.one 0 2 (.one 3 2 (.one 4 0 (.one 5 0 (.one 6 3 (.two 1
    2 3 .nil))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 3 2 (.one 4 1 (.two 1 2
    3 (.two 5 6 2 .nil)))))) (.split .fan1 6 5 true false .reducible (.split .spoke 1 6 false false
    (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 2 (.one 6 2 (.two 4 5 1 .nil))))))) (.split
    .spoke 2 6 true false .reducible (.split .hat 2 5 true false .reducible (.hubcap (.one 0 3
    (.one 1 2 (.one 2 0 (.one 3 2 (.one 6 2 (.two 4 5 1 .nil)))))))))))))

theorem hole591_ok :
    checkScript theRedpart theDruleFork [] c2holes goal591.1 goal591.2.1 goal591.2.2 hole591 =
      true := by
  decide +kernel

/-- Goal of hole 592 of the hub size 7 presentation. -/
def goal592 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr56 .pr55
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr55 (.cons .pr77 .pr69 (.cons .pr67 .pr56 (.cons
    .pr67 .pr69 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 592 of the hub size 7 presentation. -/
def hole592 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.one 4 0 (.two 1 3 4 (.two 5 6 4 .nil))))))

theorem hole592_ok :
    checkScript theRedpart theDruleFork [] c2holes goal592.1 goal592.2.1 goal592.2.2 hole592 =
      true := by
  decide +kernel

/-- Goal of hole 593 of the hub size 7 presentation. -/
def goal593 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr56 .pr55
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons
    .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr77 .pr56 (.cons
    .pr67 .pr69 (.cons .pr77 .pr55 .nil))))))))

/-- Hole 593 of the hub size 7 presentation. -/
def hole593 : Script :=
  (.hubcap (.one 0 2 (.one 1 3 (.one 2 1 (.one 3 0 (.one 5 0 (.two 4 6 4 .nil)))))))

theorem hole593_ok :
    checkScript theRedpart theDruleFork [] c2holes goal593.1 goal593.2.1 goal593.2.2 hole593 =
      true := by
  decide +kernel

/-- Goal of hole 594 of the hub size 7 presentation. -/
def goal594 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr56 .pr55
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons
    .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr55 (.cons .pr66 .pr79 (.cons .pr66 .pr56 (.cons
    .pr67 .pr69 (.cons .pr77 .pr55 .nil))))))))

/-- Hole 594 of the hub size 7 presentation. -/
def hole594 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.two 5 6 3 (.two 1 3 4 (.two 1 4 4 (.two 3 4 3 .nil)))))))

theorem hole594_ok :
    checkScript theRedpart theDruleFork [] c2holes goal594.1 goal594.2.1 goal594.2.2 hole594 =
      true := by
  decide +kernel

/-- The goals of the holes of part 17. -/
def part17Holes : List ScriptGoal :=
  [goal568, goal569, goal570, goal571, goal572, goal573, goal574, goal575, goal576, goal577,
    goal578, goal579, goal580, goal581, goal582, goal583, goal584, goal585, goal586, goal587,
    goal588, goal589, goal590, goal591, goal592, goal593, goal594]

theorem part17Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part17Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole568_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole569_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole570_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole571_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole572_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole573_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole574_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole575_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole576_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole577_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole578_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole579_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole580_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole581_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole582_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole583_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole584_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole585_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole586_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole587_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole588_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole589_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole590_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole591_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole592_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole593_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole594_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
