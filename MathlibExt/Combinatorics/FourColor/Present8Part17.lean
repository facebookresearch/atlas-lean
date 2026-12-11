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
# Presentation for hub size 8, part 17

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the presentation script for hub size 8, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Goal of hole 663 of the hub size 8 presentation. -/
def goal663 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))),
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 663 of the hub size 8 presentation. -/
def hole663 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 6 4 (.one 7 2 (.two 2 3 3 (.two
    4 5 6 .nil))))))) (.split .spoke 3 6 false false (.hubcap (.one 4 3 (.one 5 3 (.one 6 4 (.one 7
    2 (.two 0 1 5 (.two 2 3 3 .nil))))))) (.hubcap (.one 2 1 (.one 5 3 (.one 6 4 (.one 7 2 (.two 0
    1 5 (.two 3 4 5 .nil)))))))))

theorem hole663_ok :
    checkScript theRedpart theDruleFork [] c2holes goal663.1 goal663.2.1 goal663.2.2 hole663 =
      true := by
  decide +kernel

/-- Goal of hole 664 of the hub size 8 presentation. -/
def goal664 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 664 of the hub size 8 presentation. -/
def hole664 : Script :=
  (.hubcapCut (.one 6 4 (.two 0 1 5 (.two 5 7 5 (.two 2 3 3 (.two 2 4 4 (.two 3 4 6 .nil))))))
    [.leaf, .leaf, .leaf, .leaf, (.node (.hole 383) (.node (.hole 384) (.hole 385))), .leaf])

theorem hole664_ok :
    checkScript theRedpart theDruleFork [] c2holes goal664.1 goal664.2.1 goal664.2.2 hole664 =
      true := by
  decide +kernel

/-- Goal of hole 665 of the hub size 8 presentation. -/
def goal665 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))),
    (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 665 of the hub size 8 presentation. -/
def hole665 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 2 0 (.one 4 3 (.one 6 4 (.two 1 3 5 (.two
    5 7 5 .nil))))))) (.hubcap (.one 0 3 (.one 6 4 (.two 1 2 3 (.two 3 4 5 (.two 5 7 5 .nil)))))))

theorem hole665_ok :
    checkScript theRedpart theDruleFork [] c2holes goal665.1 goal665.2.1 goal665.2.2 hole665 =
      true := by
  decide +kernel

/-- Goal of hole 666 of the hub size 8 presentation. -/
def goal666 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr69 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr55 .pr59 (.cons .pr55 .pr55
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr69 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr55 .pr59 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 666 of the hub size 8 presentation. -/
def hole666 : Script :=
  (.split .hat 0 5 true false .reducible (.split .fan2 6 6 true false .reducible (.split .spoke 0 6
    false false (.hubcap (.one 6 4 (.one 7 2 (.two 0 1 3 (.two 2 5 5 (.two 3 4 6 .nil)))))) (.split
    .spoke 3 6 true false (.hubcap (.one 6 4 (.one 7 2 (.two 0 1 5 (.two 2 3 3 (.two 4 5 6
    .nil)))))) (.split .spoke 4 6 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2 1 (.one 3 2
    (.one 4 3 (.one 5 2 (.one 6 4 (.one 7 2 .nil))))))))) (.split .spoke 1 6 false false (.hubcap
    (.one 2 0 (.one 5 3 (.one 6 4 (.one 7 2 (.two 0 1 5 (.two 3 4 6 .nil))))))) (.hubcap (.one 0 2
    (.one 1 2 (.one 2 1 (.one 5 3 (.one 6 4 (.one 7 2 (.two 3 4 6 .nil))))))))))))))

theorem hole666_ok :
    checkScript theRedpart theDruleFork [] c2holes goal666.1 goal666.2.1 goal666.2.2 hole666 =
      true := by
  decide +kernel

/-- Goal of hole 667 of the hub size 8 presentation. -/
def goal667 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr69 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr69 .pr55 (.cons .pr55 .pr55
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr69 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr69 .pr55 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 667 of the hub size 8 presentation. -/
def hole667 : Script :=
  (.split .hat 5 5 true false .reducible (.split .fan1 6 6 true false .reducible (.split .spoke 0 6
    false false (.hubcap (.one 2 3 (.one 5 2 (.one 6 4 (.one 7 2 (.two 0 1 4 (.two 3 4 5
    .nil))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 2 2 (.one 5 2 (.one 6 4
    (.two 1 7 6 (.two 3 4 3 .nil))))))) (.split .spoke 1 6 true false (.hubcap (.one 0 3 (.one 5 2
    (.one 6 4 (.one 7 3 (.two 1 2 3 (.two 3 4 5 .nil))))))) (.split .spoke 3 6 false false (.hubcap
    (.one 0 3 (.one 2 0 (.one 5 2 (.one 6 4 (.two 1 7 6 (.two 3 4 5 .nil))))))) (.hubcap (.one 0 3
    (.one 1 4 (.one 4 2 (.one 5 2 (.one 6 4 (.one 7 3 (.two 2 3 2 .nil))))))))))))))

theorem hole667_ok :
    checkScript theRedpart theDruleFork [] c2holes goal667.1 goal667.2.1 goal667.2.2 hole667 =
      true := by
  decide +kernel

/-- Goal of hole 668 of the hub size 8 presentation. -/
def goal668 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons7 .pr55 .pr69 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 668 of the hub size 8 presentation. -/
def hole668 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 6 4 (.one 7 2 (.two 0 1 4 (.two 2 3 4 (.two 4 5 6
    .nil)))))) (.split .spoke 3 6 true false (.hubcap (.one 6 4 (.one 7 2 (.two 0 1 4 (.two 2 3 4
    (.two 4 5 6 .nil)))))) (.split .spoke 4 6 false false (.hubcap (.one 0 4 (.one 1 1 (.one 2 2
    (.one 3 2 (.one 4 3 (.one 5 2 (.one 6 4 (.one 7 2 .nil))))))))) (.split .hat 1 5 false false
    (.hubcap (.one 1 1 (.one 5 3 (.one 6 4 (.one 7 2 (.two 0 2 4 (.two 3 4 6 .nil))))))) (.hubcap
    (.one 5 3 (.one 6 4 (.one 7 2 (.two 3 4 6 (.two 0 1 4 (.two 0 2 5 (.two 1 2 2 .nil))))))))))))

theorem hole668_ok :
    checkScript theRedpart theDruleFork [] c2holes goal668.1 goal668.2.1 goal668.2.2 hole668 =
      true := by
  decide +kernel

/-- Goal of hole 669 of the hub size 8 presentation. -/
def goal669 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons6 .pr59 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons7 .pr55 .pr69 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 669 of the hub size 8 presentation. -/
def hole669 : Script :=
  (.split .spoke 4 6 false false (.similar 0 3 true) (.split .spoke 1 6 true false (.hubcap (.one 0
    3 (.one 6 3 (.two 1 2 3 (.two 3 4 6 (.two 5 7 5 .nil)))))) (.split .spoke 3 6 false false
    (.hubcap (.one 2 0 (.one 6 3 (.two 0 1 6 (.two 3 4 6 (.two 5 7 5 .nil)))))) (.hubcap (.one 4 3
    (.one 6 3 (.two 0 1 6 (.two 2 3 3 (.two 5 7 5 .nil)))))))))

theorem hole669_ok :
    checkScript theRedpart theDruleFork [] c2holes goal669.1 goal669.2.1 goal669.2.2 hole669 =
      true := by
  decide +kernel

/-- Goal of hole 670 of the hub size 8 presentation. -/
def goal670 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 670 of the hub size 8 presentation. -/
def hole670 : Script :=
  (.similar 0 2 false)

theorem hole670_ok :
    checkScript theRedpart theDruleFork [] c2holes goal670.1 goal670.2.1 goal670.2.2 hole670 =
      true := by
  decide +kernel

/-- Goal of hole 671 of the hub size 8 presentation. -/
def goal671 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 671 of the hub size 8 presentation. -/
def hole671 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 2 3 (.one 3 3 (.two 4 7 6 (.two 5 6 6 .nil)))))))

theorem hole671_ok :
    checkScript theRedpart theDruleFork [] c2holes goal671.1 goal671.2.1 goal671.2.2 hole671 =
      true := by
  decide +kernel

/-- Goal of hole 672 of the hub size 8 presentation. -/
def goal672 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 672 of the hub size 8 presentation. -/
def hole672 : Script :=
  (.hubcap (.one 0 4 (.one 3 2 (.one 4 0 (.one 7 4 (.two 1 2 5 (.two 5 6 5 .nil)))))))

theorem hole672_ok :
    checkScript theRedpart theDruleFork [] c2holes goal672.1 goal672.2.1 goal672.2.2 hole672 =
      true := by
  decide +kernel

/-- Goal of hole 673 of the hub size 8 presentation. -/
def goal673 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 673 of the hub size 8 presentation. -/
def hole673 : Script :=
  (.hubcap (.one 3 3 (.one 4 2 (.one 5 0 (.one 6 3 (.two 0 1 6 (.two 2 7 6 .nil)))))))

theorem hole673_ok :
    checkScript theRedpart theDruleFork [] c2holes goal673.1 goal673.2.1 goal673.2.2 hole673 =
      true := by
  decide +kernel

/-- Goal of hole 674 of the hub size 8 presentation. -/
def goal674 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 674 of the hub size 8 presentation. -/
def hole674 : Script :=
  (.hubcap (.one 0 4 (.one 3 3 (.one 6 0 (.one 7 3 (.two 1 2 5 (.two 4 5 5 .nil)))))))

theorem hole674_ok :
    checkScript theRedpart theDruleFork [] c2holes goal674.1 goal674.2.1 goal674.2.2 hole674 =
      true := by
  decide +kernel

/-- Goal of hole 675 of the hub size 8 presentation. -/
def goal675 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 675 of the hub size 8 presentation. -/
def hole675 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 7 4 (.two 3 4 5 (.two 5 6 6 .nil)))))))

theorem hole675_ok :
    checkScript theRedpart theDruleFork [] c2holes goal675.1 goal675.2.1 goal675.2.2 hole675 =
      true := by
  decide +kernel

/-- Goal of hole 676 of the hub size 8 presentation. -/
def goal676 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr69
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 676 of the hub size 8 presentation. -/
def hole676 : Script :=
  (.hubcap (.one 2 0 (.one 7 4 (.two 0 1 5 (.two 3 4 5 (.two 5 6 6 .nil))))))

theorem hole676_ok :
    checkScript theRedpart theDruleFork [] c2holes goal676.1 goal676.2.1 goal676.2.2 hole676 =
      true := by
  decide +kernel

/-- Goal of hole 677 of the hub size 8 presentation. -/
def goal677 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 (.cons .pr59 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69
    (.cons .pr67 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 677 of the hub size 8 presentation. -/
def hole677 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 3 2 (.one 6 3 (.two 0 1 6 (.two 2 7 6 (.two 4 5 3
    .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 4 (.one 3 2 (.one 4 1 (.one 5 2
    (.one 6 3 (.one 7 3 (.two 1 2 5 .nil)))))))) (.split .spoke 0 6 false false (.hubcap (.one 0 4
    (.one 3 2 (.one 4 1 (.one 7 3 (.two 1 2 4 (.two 5 6 6 .nil))))))) (.split .spoke 1 6 true false
    (.hubcap (.one 3 2 (.one 4 1 (.two 0 1 5 (.two 2 6 5 (.two 5 7 7 .nil)))))) (.split .spoke 2 6
    false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 1 (.one 7 4 (.two 5 6 6
    .nil)))))))) (.hubcap (.one 0 3 (.one 2 1 (.one 3 2 (.one 4 1 (.two 1 6 6 (.two 5 7 7
    .nil))))))))))))

theorem hole677_ok :
    checkScript theRedpart theDruleFork [] c2holes goal677.1 goal677.2.1 goal677.2.2 hole677 =
      true := by
  decide +kernel

/-- Goal of hole 678 of the hub size 8 presentation. -/
def goal678 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr55 .pr69
    (.cons .pr67 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 678 of the hub size 8 presentation. -/
def hole678 : Script :=
  (.hubcap (.two 0 1 4 (.two 2 7 6 (.two 3 4 5 (.two 5 6 5 .nil)))))

theorem hole678_ok :
    checkScript theRedpart theDruleFork [] c2holes goal678.1 goal678.2.1 goal678.2.2 hole678 =
      true := by
  decide +kernel

/-- Goal of hole 679 of the hub size 8 presentation. -/
def goal679 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr69
    (.cons .pr77 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 679 of the hub size 8 presentation. -/
def hole679 : Script :=
  (.hubcap (.one 3 2 (.one 6 3 (.two 0 1 5 (.two 2 7 6 (.two 4 5 4 .nil))))))

theorem hole679_ok :
    checkScript theRedpart theDruleFork [] c2holes goal679.1 goal679.2.1 goal679.2.2 hole679 =
      true := by
  decide +kernel

/-- Goal of hole 680 of the hub size 8 presentation. -/
def goal680 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons6 .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr69
    (.cons6 .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 680 of the hub size 8 presentation. -/
def hole680 : Script :=
  .reducible

theorem hole680_ok :
    checkScript theRedpart theDruleFork [] c2holes goal680.1 goal680.2.1 goal680.2.2 hole680 =
      true := by
  decide +kernel

/-- Goal of hole 681 of the hub size 8 presentation. -/
def goal681 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr69
    (.cons6 .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 681 of the hub size 8 presentation. -/
def hole681 : Script :=
  (.hubcap (.one 0 4 (.one 3 3 (.one 4 2 (.one 7 3 (.two 1 2 4 (.two 5 6 4 .nil)))))))

theorem hole681_ok :
    checkScript theRedpart theDruleFork [] c2holes goal681.1 goal681.2.1 goal681.2.2 hole681 =
      true := by
  decide +kernel

/-- Goal of hole 682 of the hub size 8 presentation. -/
def goal682 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr69
    (.cons6 .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 682 of the hub size 8 presentation. -/
def hole682 : Script :=
  (.split .hat 6 5 true false .reducible (.split .spoke 0 6 false false (.hubcap (.one 3 3 (.one 4
    2 (.one 7 3 (.two 5 6 5 (.two 0 1 5 (.two 0 2 6 (.two 1 2 4 .nil)))))))) (.split .spoke 2 6
    true false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 3 (.one 4 2 (.one 5 4 (.one 6 2 (.one
    7 3 .nil))))))))) (.split .hat 2 5 false false (.hubcap (.one 2 1 (.one 3 3 (.one 4 2 (.one 7 4
    (.two 0 1 5 (.two 5 6 5 .nil))))))) (.split .hat 5 5 false false (.hubcap (.one 3 3 (.one 4 2
    (.two 0 1 5 (.two 2 6 5 (.two 5 7 5 .nil)))))) (.hubcap (.one 2 3 (.one 3 3 (.one 4 2 (.one 7 3
    (.two 0 1 4 (.two 5 6 5 .nil))))))))))))

theorem hole682_ok :
    checkScript theRedpart theDruleFork [] c2holes goal682.1 goal682.2.1 goal682.2.2 hole682 =
      true := by
  decide +kernel

/-- Goal of hole 683 of the hub size 8 presentation. -/
def goal683 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr77 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr69
    (.cons .pr67 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 683 of the hub size 8 presentation. -/
def hole683 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 7 3 (.two 3 4 5 (.two
    5 6 5 .nil))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 7 4 (.two 1 2 3 (.two
    3 4 5 (.two 5 6 5 .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 3 (.one 7 3 (.two
    1 2 5 (.two 3 4 5 (.two 5 6 4 .nil)))))) (.split .hat 2 5 true false (.hubcap (.one 0 2 (.one 7
    3 (.two 1 2 5 (.two 3 4 5 (.two 5 6 5 .nil)))))) (.split .hat 1 5 false false (.hubcap (.one 0
    3 (.one 7 4 (.two 1 2 3 (.two 3 4 5 (.two 5 6 5 .nil)))))) (.split .hat 6 5 true false (.hubcap
    (.one 0 3 (.one 3 2 (.one 6 3 (.one 7 4 (.two 1 2 5 (.two 4 5 3 .nil))))))) (.split .hat 7 5
    false false (.hubcap (.one 0 2 (.one 7 3 (.two 1 2 5 (.two 3 4 5 (.two 5 6 5 .nil))))))
    (.hubcap (.one 2 2 (.one 7 4 (.two 0 1 5 (.two 3 4 5 (.two 5 6 4 .nil)))))))))))))

theorem hole683_ok :
    checkScript theRedpart theDruleFork [] c2holes goal683.1 goal683.2.1 goal683.2.2 hole683 =
      true := by
  decide +kernel

/-- Goal of hole 684 of the hub size 8 presentation. -/
def goal684 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 684 of the hub size 8 presentation. -/
def hole684 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 3 3 (.two 4 7 7 (.two 5 6 5 .nil)))))))

theorem hole684_ok :
    checkScript theRedpart theDruleFork [] c2holes goal684.1 goal684.2.1 goal684.2.2 hole684 =
      true := by
  decide +kernel

/-- Goal of hole 685 of the hub size 8 presentation. -/
def goal685 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 685 of the hub size 8 presentation. -/
def hole685 : Script :=
  (.hubcap (.one 2 0 (.one 3 3 (.two 0 1 5 (.two 4 7 7 (.two 5 6 5 .nil))))))

theorem hole685_ok :
    checkScript theRedpart theDruleFork [] c2holes goal685.1 goal685.2.1 goal685.2.2 hole685 =
      true := by
  decide +kernel

/-- Goal of hole 686 of the hub size 8 presentation. -/
def goal686 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 686 of the hub size 8 presentation. -/
def hole686 : Script :=
  (.split .hat 4 5 false false (.similar 0 1 true) (.split .hat 7 5 false false (.similar 0 4
    false) (.split .spoke 4 6 true false .reducible (.split .spoke 6 6 true false .reducible
    (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 3 2 (.one 5 0 (.one 7 3 (.two 4 6 6
    .nil))))))))))))

theorem hole686_ok :
    checkScript theRedpart theDruleFork [] c2holes goal686.1 goal686.2.1 goal686.2.2 hole686 =
      true := by
  decide +kernel

/-- Goal of hole 687 of the hub size 8 presentation. -/
def goal687 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr79 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 687 of the hub size 8 presentation. -/
def hole687 : Script :=
  (.hubcap (.one 0 4 (.two 1 2 4 (.two 4 7 5 (.two 3 5 4 (.two 3 6 6 (.two 5 6 5 .nil)))))))

theorem hole687_ok :
    checkScript theRedpart theDruleFork [] c2holes goal687.1 goal687.2.1 goal687.2.2 hole687 =
      true := by
  decide +kernel

/-- Goal of hole 688 of the hub size 8 presentation. -/
def goal688 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr69 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 688 of the hub size 8 presentation. -/
def hole688 : Script :=
  (.hubcapCut (.one 0 3 (.two 1 2 4 (.two 3 7 5 (.two 4 5 5 (.two 4 6 7 (.two 5 6 5 .nil))))))
    [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf])

theorem hole688_ok :
    checkScript theRedpart theDruleFork [] c2holes goal688.1 goal688.2.1 goal688.2.2 hole688 =
      true := by
  decide +kernel

/-- Goal of hole 689 of the hub size 8 presentation. -/
def goal689 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr55 (.cons .pr66 .pr79 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 689 of the hub size 8 presentation. -/
def hole689 : Script :=
  (.hubcapCut (.one 2 3 (.two 0 3 5 (.two 1 7 4 (.two 4 5 5 (.two 4 6 7 (.two 5 6 5 .nil))))))
    [.leaf, .leaf, .leaf, .leaf, (.node (.hole 386) (.hole 387)), .leaf])

theorem hole689_ok :
    checkScript theRedpart theDruleFork [] c2holes goal689.1 goal689.2.1 goal689.2.2 hole689 =
      true := by
  decide +kernel

/-- Goal of hole 690 of the hub size 8 presentation. -/
def goal690 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr69
    (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 690 of the hub size 8 presentation. -/
def hole690 : Script :=
  (.hubcap (.one 3 2 (.two 0 1 5 (.two 2 7 6 (.two 4 5 4 (.two 4 6 6 (.two 5 6 5 .nil)))))))

theorem hole690_ok :
    checkScript theRedpart theDruleFork [] c2holes goal690.1 goal690.2.1 goal690.2.2 hole690 =
      true := by
  decide +kernel

/-- Goal of hole 691 of the hub size 8 presentation. -/
def goal691 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr55
    (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 691 of the hub size 8 presentation. -/
def hole691 : Script :=
  (.hubcap (.one 0 4 (.one 3 2 (.two 1 2 4 (.two 4 7 6 (.two 5 6 4 .nil))))))

theorem hole691_ok :
    checkScript theRedpart theDruleFork [] c2holes goal691.1 goal691.2.1 goal691.2.2 hole691 =
      true := by
  decide +kernel

/-- The goals of the holes of part 17. -/
def part17Holes : List ScriptGoal :=
  [goal663, goal664, goal665, goal666, goal667, goal668, goal669, goal670, goal671, goal672,
    goal673, goal674, goal675, goal676, goal677, goal678, goal679, goal680, goal681, goal682,
    goal683, goal684, goal685, goal686, goal687, goal688, goal689, goal690, goal691]

theorem part17Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part17Holes, g.Holds := by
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
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole689_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole690_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole691_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
