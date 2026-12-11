/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present9.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present9Cuts

/-!
# Presentation for hub size 9, part 3

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): subtrees of the presentation script for hub size 9, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Goal of hole 83 of the hub size 9 presentation. -/
def goal83 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr55 .pr79 .nil))))))))))

/-- Hole 83 of the hub size 9 presentation. -/
def hole83 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 3 (.one 4 2 (.one 6 4 (.one 7 5 (.two 2
    8 6 (.two 3 5 7 .nil)))))))) (.split .hat 6 6 true false .reducible (.split .hat 1 5 true false
    (.hubcap (.one 2 3 (.one 3 5 (.one 4 3 (.one 5 3 (.one 6 4 (.one 7 5 (.one 8 3 (.two 0 1 4
    .nil))))))))) (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 3 (.one 3 4
    (.one 4 3 (.one 6 4 (.one 7 5 (.two 5 8 6 .nil))))))))) (.split .hat 3 5 false false (.hubcap
    (.one 0 3 (.one 1 3 (.one 3 4 (.one 6 4 (.one 7 5 (.two 2 8 6 (.two 4 5 5 .nil)))))))) (.split
    .fan1 3 5 true false .reducible (.split .hat 4 5 false false (.hubcap (.one 0 2 (.one 1 3 (.one
    2 4 (.one 3 4 (.one 4 2 (.one 6 4 (.one 7 5 (.two 5 8 6 .nil))))))))) (.hubcap (.one 0 2 (.one
    1 3 (.one 2 4 (.one 3 5 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 5 (.one 8 4 .nil)))))))))))))))))

theorem hole83_ok :
    checkScript theRedpart theDruleFork [] c2holes goal83.1 goal83.2.1 goal83.2.2 hole83 =
      true := by
  decide +kernel

/-- Goal of hole 84 of the hub size 9 presentation. -/
def goal84 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr55 .pr79 .nil))))))))))

/-- Hole 84 of the hub size 9 presentation. -/
def hole84 : Script :=
  (.split .spoke 0 6 true false (.hubcap (.one 0 1 (.one 1 3 (.one 2 2 (.one 3 4 (.one 4 3 (.one 5
    5 (.one 6 4 (.one 7 5 (.one 8 3 .nil)))))))))) (.split .spoke 1 6 false false (.hubcap (.one 2
    2 (.one 3 4 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 3 (.two 0 1 4 .nil))))))))) (.split
    .hat 1 5 true false .reducible (.split .spoke 3 6 true false (.hubcap (.one 0 3 (.one 1 1 (.one
    2 2 (.one 3 3 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 3 .nil)))))))))) (.split .hat 1 6
    false false (.hubcap (.one 0 2 (.one 2 3 (.one 6 4 (.one 7 5 (.one 8 3 (.two 1 4 5 (.two 3 5 8
    .nil)))))))) (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 5 5
    (.one 6 4 (.one 7 5 (.one 8 3 (.two 3 4 6 .nil))))))))) (.split .fan1 1 5 true false .reducible
    (.split .hat 3 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 3 (.one 5 5 (.one 6 4 (.one 7
    5 (.one 8 3 (.two 3 4 5 .nil))))))))) (.hubcap (.one 0 2 (.one 1 3 (.one 2 3 (.one 3 4 (.one 4
    2 (.one 5 4 (.one 6 4 (.one 7 5 (.one 8 3 .nil))))))))))))))))))

theorem hole84_ok :
    checkScript theRedpart theDruleFork [] c2holes goal84.1 goal84.2.1 goal84.2.2 hole84 =
      true := by
  decide +kernel

/-- Goal of hole 85 of the hub size 9 presentation. -/
def goal85 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 85 of the hub size 9 presentation. -/
def hole85 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 3 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8
    4 .nil))))))))))

theorem hole85_ok :
    checkScript theRedpart theDruleFork [] c2holes goal85.1 goal85.2.1 goal85.2.2 hole85 =
      true := by
  decide +kernel

/-- Goal of hole 86 of the hub size 9 presentation. -/
def goal86 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 86 of the hub size 9 presentation. -/
def hole86 : Script :=
  (.hubcap (.one 2 3 (.one 3 0 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.two 0 1 6
    .nil)))))))))

theorem hole86_ok :
    checkScript theRedpart theDruleFork [] c2holes goal86.1 goal86.2.1 goal86.2.2 hole86 =
      true := by
  decide +kernel

/-- Goal of hole 87 of the hub size 9 presentation. -/
def goal87 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 87 of the hub size 9 presentation. -/
def hole87 : Script :=
  (.hubcap (.one 0 4 (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5 0 (.one 7 5 (.two 6 8 7
    .nil)))))))))

theorem hole87_ok :
    checkScript theRedpart theDruleFork [] c2holes goal87.1 goal87.2.1 goal87.2.2 hole87 =
      true := by
  decide +kernel

/-- Goal of hole 88 of the hub size 9 presentation. -/
def goal88 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 88 of the hub size 9 presentation. -/
def hole88 : Script :=
  (.split .spoke 0 7 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5
    2 (.one 7 5 (.two 6 8 7 .nil))))))))) (.hubcap (.one 4 3 (.one 5 2 (.one 7 5 (.two 0 1 6 (.two
    2 3 7 (.two 6 8 7 .nil))))))))

theorem hole88_ok :
    checkScript theRedpart theDruleFork [] c2holes goal88.1 goal88.2.1 goal88.2.2 hole88 =
      true := by
  decide +kernel

/-- Goal of hole 89 of the hub size 9 presentation. -/
def goal89 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 89 of the hub size 9 presentation. -/
def hole89 : Script :=
  (.hubcapCut (.one 0 0 (.one 1 3 (.one 4 3 (.one 6 4 (.one 7 5 (.one 8 4 (.two 2 3 7 (.two 2 5 8
    (.two 3 5 8 .nil))))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 64)
    (.node (.hole 65) (.node (.hole 66) (.node (.hole 67) (.node (.hole 68) (.node (.hole 69)
    (.node (.hole 70) (.node (.hole 71) (.node (.hole 72) (.node (.hole 73) (.node (.hole 74)
    (.node (.hole 75) (.hole 76))))))))))))), (.node (.hole 77) (.node (.hole 78) (.node (.hole 79)
    (.node (.hole 80) (.node (.hole 81) (.node (.hole 82) (.node (.hole 83) (.node (.hole 84)
    (.node (.hole 85) (.node (.hole 86) (.node (.hole 87) (.hole 88))))))))))))])

theorem hole89_ok :
    checkScript theRedpart theDruleFork [] c2holes goal89.1 goal89.2.1 goal89.2.2 hole89 =
      true := by
  decide +kernel

/-- Goal of hole 90 of the hub size 9 presentation. -/
def goal90 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 90 of the hub size 9 presentation. -/
def hole90 : Script :=
  .reducible

theorem hole90_ok :
    checkScript theRedpart theDruleFork [] c2holes goal90.1 goal90.2.1 goal90.2.2 hole90 =
      true := by
  decide +kernel

/-- Goal of hole 91 of the hub size 9 presentation. -/
def goal91 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr56 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr55 .pr56 .nil))))))))))

/-- Hole 91 of the hub size 9 presentation. -/
def hole91 : Script :=
  .reducible

theorem hole91_ok :
    checkScript theRedpart theDruleFork [] c2holes goal91.1 goal91.2.1 goal91.2.2 hole91 =
      true := by
  decide +kernel

/-- Goal of hole 92 of the hub size 9 presentation. -/
def goal92 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr69 (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr55 .pr79 .nil))))))))))

/-- Hole 92 of the hub size 9 presentation. -/
def hole92 : Script :=
  (.split .spoke 0 7 false false (.hubcap (.one 0 2 (.one 1 3 (.one 6 4 (.one 7 5 (.one 8 3 (.two 2
    3 7 (.two 4 5 6 .nil)))))))) (.hubcap (.one 6 4 (.one 7 5 (.one 8 3 (.two 0 1 6 (.two 2 3 6
    (.two 4 5 6 .nil))))))))

theorem hole92_ok :
    checkScript theRedpart theDruleFork [] c2holes goal92.1 goal92.2.1 goal92.2.2 hole92 =
      true := by
  decide +kernel

/-- Goal of hole 93 of the hub size 9 presentation. -/
def goal93 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr55 (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr55 .pr79 .nil))))))))))

/-- Hole 93 of the hub size 9 presentation. -/
def hole93 : Script :=
  (.hubcap (.one 0 2 (.one 1 3 (.one 6 4 (.one 7 5 (.one 8 3 (.two 2 4 6 (.two 3 5 7 .nil))))))))

theorem hole93_ok :
    checkScript theRedpart theDruleFork [] c2holes goal93.1 goal93.2.1 goal93.2.2 hole93 =
      true := by
  decide +kernel

/-- Goal of hole 94 of the hub size 9 presentation. -/
def goal94 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr55 (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr55 .pr79 .nil))))))))))

/-- Hole 94 of the hub size 9 presentation. -/
def hole94 : Script :=
  (.split .spoke 5 6 false false (.hubcap (.one 6 4 (.one 7 5 (.one 8 3 (.two 0 1 6 (.two 2 3 6
    (.two 4 5 6 .nil))))))) (.split .fan1 5 5 true false .reducible (.split .spoke 2 6 false false
    (.hubcap (.one 0 4 (.one 1 2 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 3 (.two 2 3 4
    .nil))))))))) (.hubcap (.one 2 3 (.one 4 3 (.one 6 4 (.one 7 5 (.one 8 3 (.two 0 1 6 (.two 3 5
    6 .nil)))))))))))

theorem hole94_ok :
    checkScript theRedpart theDruleFork [] c2holes goal94.1 goal94.2.1 goal94.2.2 hole94 =
      true := by
  decide +kernel

/-- Goal of hole 95 of the hub size 9 presentation. -/
def goal95 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr66 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 95 of the hub size 9 presentation. -/
def hole95 : Script :=
  (.hubcapCut (.one 4 3 (.one 6 3 (.one 7 4 (.one 8 3 (.two 0 1 6 (.two 2 3 7 (.two 2 5 8 (.two 3 5
    8 .nil)))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 89) (.node (.hole 90)
    (.node (.hole 91) (.node (.hole 92) (.node (.hole 93) (.node (.hole 94) (.node (.hole 95)
    (.hole 96)))))))), (.node (.hole 97) (.node (.hole 98) (.node (.hole 99) (.node (.hole 100)
    (.node (.hole 101) (.node (.hole 102) (.hole 103)))))))])

theorem hole95_ok :
    checkScript theRedpart theDruleFork [] c2holes goal95.1 goal95.2.1 goal95.2.2 hole95 =
      true := by
  decide +kernel

/-- Goal of hole 96 of the hub size 9 presentation. -/
def goal96 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr55 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 96 of the hub size 9 presentation. -/
def hole96 : Script :=
  (.split .hat 8 6 true false .reducible (.split .spoke 0 7 false false (.hubcapCut (.one 0 2 (.one
    1 3 (.one 4 3 (.one 6 4 (.one 7 4 (.one 8 3 (.two 2 3 7 (.two 2 5 8 (.two 3 5 8 .nil)))))))))
    [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 104) (.node (.hole 105) (.node
    (.hole 106) (.node (.hole 107) (.node (.hole 108) (.node (.hole 109) (.hole 110))))))), (.node
    (.hole 111) (.node (.hole 112) (.node (.hole 113) (.hole 114))))]) (.hubcap (.one 1 2 (.one 4 3
    (.one 6 4 (.one 7 4 (.one 8 3 (.two 0 5 8 (.two 2 3 6 .nil))))))))))

theorem hole96_ok :
    checkScript theRedpart theDruleFork [] c2holes goal96.1 goal96.2.1 goal96.2.2 hole96 =
      true := by
  decide +kernel

/-- Goal of hole 97 of the hub size 9 presentation. -/
def goal97 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 97 of the hub size 9 presentation. -/
def hole97 : Script :=
  (.split .hat 8 5 false false (.hubcapCut (.one 1 3 (.one 4 3 (.one 7 4 (.one 8 3 (.two 0 6 6
    (.two 2 3 7 (.two 2 5 8 (.two 3 5 8 .nil)))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf,
    (.node (.hole 115) (.node (.hole 116) (.node (.hole 117) (.node (.hole 118) (.node (.hole 119)
    (.node (.hole 120) (.hole 121))))))), (.node (.hole 122) (.node (.hole 123) (.node (.hole 124)
    (.hole 125))))]) (.split .spoke 5 6 false false (.similar 0 3 true) (.split .spoke 2 6 false
    false (.hubcap (.one 1 2 (.one 4 3 (.one 6 4 (.one 7 5 (.one 8 4 (.two 0 5 8 (.two 2 3 4
    .nil)))))))) (.split .spoke 3 6 true false (.hubcap (.one 0 2 (.one 1 3 (.one 2 4 (.one 3 3
    (.one 4 2 (.one 5 3 (.one 6 4 (.one 7 5 (.one 8 4 .nil)))))))))) (.split .spoke 0 7 false false
    (.split .hat 1 5 false false (.hubcap (.one 0 0 (.one 1 3 (.one 2 2 (.one 3 4 (.one 4 3 (.one 5
    5 (.one 6 4 (.one 7 5 (.one 8 4 .nil)))))))))) (.split .hat 2 5 false false (.hubcap (.one 0 1
    (.one 1 2 (.one 2 2 (.one 3 4 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 .nil))))))))))
    (.hubcap (.one 0 1 (.one 1 3 (.one 2 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.two 3 4 5
    .nil))))))))))) (.split .hat 2 5 false false (.hubcap (.one 1 2 (.one 7 5 (.one 8 4 (.two 0 5 8
    (.two 2 6 5 (.two 3 4 6 .nil))))))) (.hubcap (.one 1 3 (.one 7 5 (.one 8 4 (.two 0 5 7 (.two 2
    6 6 (.two 3 4 5 .nil)))))))))))))

theorem hole97_ok :
    checkScript theRedpart theDruleFork [] c2holes goal97.1 goal97.2.1 goal97.2.2 hole97 =
      true := by
  decide +kernel

/-- Goal of hole 98 of the hub size 9 presentation. -/
def goal98 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 98 of the hub size 9 presentation. -/
def hole98 : Script :=
  (.split .spoke 5 6 false false (.similar 0 3 true) (.split .hat 6 5 true false .reducible (.split
    .hat 0 5 true false .reducible (.hubcap (.two 1 2 5 (.two 3 4 5 (.two 6 8 7 (.two 0 5 9 (.two 0
    7 9 (.two 5 7 9 .nil))))))))))

theorem hole98_ok :
    checkScript theRedpart theDruleFork [] c2holes goal98.1 goal98.2.1 goal98.2.2 hole98 =
      true := by
  decide +kernel

/-- Goal of hole 99 of the hub size 9 presentation. -/
def goal99 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 99 of the hub size 9 presentation. -/
def hole99 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.two 2 3 7
    .nil)))))))))

theorem hole99_ok :
    checkScript theRedpart theDruleFork [] c2holes goal99.1 goal99.2.1 goal99.2.2 hole99 =
      true := by
  decide +kernel

/-- Goal of hole 100 of the hub size 9 presentation. -/
def goal100 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 100 of the hub size 9 presentation. -/
def hole100 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 3 4 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8
    4 .nil))))))))))

theorem hole100_ok :
    checkScript theRedpart theDruleFork [] c2holes goal100.1 goal100.2.1 goal100.2.2 hole100 =
      true := by
  decide +kernel

/-- Goal of hole 101 of the hub size 9 presentation. -/
def goal101 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 101 of the hub size 9 presentation. -/
def hole101 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 3 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8
    4 .nil))))))))))

theorem hole101_ok :
    checkScript theRedpart theDruleFork [] c2holes goal101.1 goal101.2.1 goal101.2.2 hole101 =
      true := by
  decide +kernel

/-- Goal of hole 102 of the hub size 9 presentation. -/
def goal102 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 102 of the hub size 9 presentation. -/
def hole102 : Script :=
  (.hubcap (.one 0 4 (.one 3 0 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.two 1 2 5
    .nil)))))))))

theorem hole102_ok :
    checkScript theRedpart theDruleFork [] c2holes goal102.1 goal102.2.1 goal102.2.2 hole102 =
      true := by
  decide +kernel

/-- Goal of hole 103 of the hub size 9 presentation. -/
def goal103 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 103 of the hub size 9 presentation. -/
def hole103 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 5 (.one 8 4 (.two 1 2 6
    .nil)))))))))

theorem hole103_ok :
    checkScript theRedpart theDruleFork [] c2holes goal103.1 goal103.2.1 goal103.2.2 hole103 =
      true := by
  decide +kernel

/-- Goal of hole 104 of the hub size 9 presentation. -/
def goal104 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 104 of the hub size 9 presentation. -/
def hole104 : Script :=
  (.hubcap (.one 7 5 (.two 0 1 5 (.two 2 3 7 (.two 4 5 6 (.two 6 8 7 .nil))))))

theorem hole104_ok :
    checkScript theRedpart theDruleFork [] c2holes goal104.1 goal104.2.1 goal104.2.2 hole104 =
      true := by
  decide +kernel

/-- Goal of hole 105 of the hub size 9 presentation. -/
def goal105 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 105 of the hub size 9 presentation. -/
def hole105 : Script :=
  (.hubcap (.one 6 4 (.one 7 5 (.one 8 4 (.two 0 1 6 (.two 2 3 5 (.two 4 5 6 .nil)))))))

theorem hole105_ok :
    checkScript theRedpart theDruleFork [] c2holes goal105.1 goal105.2.1 goal105.2.2 hole105 =
      true := by
  decide +kernel

/-- Goal of hole 106 of the hub size 9 presentation. -/
def goal106 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 106 of the hub size 9 presentation. -/
def hole106 : Script :=
  (.hubcap (.one 6 4 (.one 7 5 (.one 8 4 (.two 0 1 5 (.two 2 3 6 (.two 4 5 6 .nil)))))))

theorem hole106_ok :
    checkScript theRedpart theDruleFork [] c2holes goal106.1 goal106.2.1 goal106.2.2 hole106 =
      true := by
  decide +kernel

/-- Goal of hole 107 of the hub size 9 presentation. -/
def goal107 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr79 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 107 of the hub size 9 presentation. -/
def hole107 : Script :=
  (.hubcap (.one 1 2 (.one 7 5 (.one 8 4 (.two 0 6 6 (.two 2 3 7 (.two 4 5 6 .nil)))))))

theorem hole107_ok :
    checkScript theRedpart theDruleFork [] c2holes goal107.1 goal107.2.1 goal107.2.2 hole107 =
      true := by
  decide +kernel

/-- Goal of hole 108 of the hub size 9 presentation. -/
def goal108 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr79 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 108 of the hub size 9 presentation. -/
def hole108 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 6 4 (.one 7 5 (.one 8 4 (.two 2 3 5 (.two 4 5 6 .nil))))))))

theorem hole108_ok :
    checkScript theRedpart theDruleFork [] c2holes goal108.1 goal108.2.1 goal108.2.2 hole108 =
      true := by
  decide +kernel

/-- Goal of hole 109 of the hub size 9 presentation. -/
def goal109 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr79 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 109 of the hub size 9 presentation. -/
def hole109 : Script :=
  (.hubcap (.one 7 5 (.two 0 1 5 (.two 2 3 7 (.two 4 5 6 (.two 6 8 7 .nil))))))

theorem hole109_ok :
    checkScript theRedpart theDruleFork [] c2holes goal109.1 goal109.2.1 goal109.2.2 hole109 =
      true := by
  decide +kernel

/-- Goal of hole 110 of the hub size 9 presentation. -/
def goal110 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr56 .pr55 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr56 .pr55 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 110 of the hub size 9 presentation. -/
def hole110 : Script :=
  .reducible

theorem hole110_ok :
    checkScript theRedpart theDruleFork [] c2holes goal110.1 goal110.2.1 goal110.2.2 hole110 =
      true := by
  decide +kernel

/-- Goal of hole 111 of the hub size 9 presentation. -/
def goal111 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr66 .pr69 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 111 of the hub size 9 presentation. -/
def hole111 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 4 2 (.one 5 4 (.one 7 5 (.two 2
    3 5 (.two 6 8 7 .nil)))))))) (.split .spoke 5 7 false false (.hubcap (.one 0 4 (.one 3 4 (.one
    4 3 (.one 5 2 (.one 7 5 (.two 1 2 5 (.two 6 8 7 .nil)))))))) (.split .hat 2 5 false false
    (.hubcap (.one 0 4 (.one 3 4 (.one 7 5 (.two 1 2 4 (.two 4 5 6 (.two 6 8 7 .nil))))))) (.split
    .hat 3 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 2 (.one 3 3 (.one 7 5 (.two 4 5 6
    (.two 6 8 7 .nil)))))))) (.split .hat 4 5 false false (.hubcap (.one 0 4 (.one 3 3 (.one 4 2
    (.one 5 4 (.one 7 5 (.two 1 2 5 (.two 6 8 7 .nil)))))))) (.split .hat 6 5 true false .reducible
    (.split .fan1 3 5 true false .reducible (.split .hat 1 5 true false (.hubcap (.one 0 4 (.one 4
    3 (.one 7 5 (.two 1 5 5 (.two 2 3 6 (.two 6 8 7 .nil))))))) (.split .hat 3 5 false false
    (.hubcap (.one 0 4 (.one 4 3 (.one 7 5 (.two 1 2 5 (.two 3 5 6 (.two 6 8 7 .nil))))))) (.hubcap
    (.one 0 4 (.one 3 4 (.one 4 3 (.one 5 3 (.one 7 5 (.two 1 2 4 (.two 6 8 7 .nil)))))))))))))))))

theorem hole111_ok :
    checkScript theRedpart theDruleFork [] c2holes goal111.1 goal111.2.1 goal111.2.2 hole111 =
      true := by
  decide +kernel

/-- Goal of hole 112 of the hub size 9 presentation. -/
def goal112 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr55 .pr69 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 112 of the hub size 9 presentation. -/
def hole112 : Script :=
  (.split .hat 8 6 true false .reducible (.split .spoke 3 6 false false (.hubcap (.one 2 2 (.one 3
    4 (.one 4 2 (.one 5 3 (.one 6 4 (.one 7 5 (.one 8 4 (.two 0 1 6 .nil))))))))) (.split .spoke 5
    7 false false (.hubcap (.one 4 3 (.one 7 5 (.one 8 4 (.two 0 1 6 (.two 2 3 7 (.two 5 6 5
    .nil))))))) (.hubcap (.one 4 3 (.one 7 5 (.one 8 4 (.two 0 1 6 (.two 2 3 6 (.two 5 6 6
    .nil))))))))))

theorem hole112_ok :
    checkScript theRedpart theDruleFork [] c2holes goal112.1 goal112.2.1 goal112.2.2 hole112 =
      true := by
  decide +kernel

/-- Goal of hole 113 of the hub size 9 presentation. -/
def goal113 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 113 of the hub size 9 presentation. -/
def hole113 : Script :=
  (.hubcap (.one 2 0 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.two 0 8 6 (.two 1 3 7 .nil))))))))

theorem hole113_ok :
    checkScript theRedpart theDruleFork [] c2holes goal113.1 goal113.2.1 goal113.2.2 hole113 =
      true := by
  decide +kernel

/-- Goal of hole 114 of the hub size 9 presentation. -/
def goal114 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 114 of the hub size 9 presentation. -/
def hole114 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.two 2 3 3
    .nil)))))))))

theorem hole114_ok :
    checkScript theRedpart theDruleFork [] c2holes goal114.1 goal114.2.1 goal114.2.2 hole114 =
      true := by
  decide +kernel

/-- Goal of hole 115 of the hub size 9 presentation. -/
def goal115 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr79 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 115 of the hub size 9 presentation. -/
def hole115 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.two 2 3 5
    .nil)))))))))

theorem hole115_ok :
    checkScript theRedpart theDruleFork [] c2holes goal115.1 goal115.2.1 goal115.2.2 hole115 =
      true := by
  decide +kernel

/-- Goal of hole 116 of the hub size 9 presentation. -/
def goal116 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr79 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 116 of the hub size 9 presentation. -/
def hole116 : Script :=
  (.hubcap (.one 2 0 (.one 3 4 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.two 0 1 5
    .nil)))))))))

theorem hole116_ok :
    checkScript theRedpart theDruleFork [] c2holes goal116.1 goal116.2.1 goal116.2.2 hole116 =
      true := by
  decide +kernel

/-- Goal of hole 117 of the hub size 9 presentation. -/
def goal117 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr69 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr77 .pr69 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 117 of the hub size 9 presentation. -/
def hole117 : Script :=
  (.hubcap (.one 3 2 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.two 0 8 7 (.two 1 2 4 .nil))))))))

theorem hole117_ok :
    checkScript theRedpart theDruleFork [] c2holes goal117.1 goal117.2.1 goal117.2.2 hole117 =
      true := by
  decide +kernel

/-- Goal of hole 118 of the hub size 9 presentation. -/
def goal118 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr77 .pr55 (.cons .pr55 .pr69
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 118 of the hub size 9 presentation. -/
def hole118 : Script :=
  (.hubcap (.one 4 3 (.one 6 4 (.one 7 5 (.two 0 1 6 (.two 2 3 4 (.two 5 8 8 .nil)))))))

theorem hole118_ok :
    checkScript theRedpart theDruleFork [] c2holes goal118.1 goal118.2.1 goal118.2.2 hole118 =
      true := by
  decide +kernel

/-- Goal of hole 119 of the hub size 9 presentation. -/
def goal119 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr77 .pr55 (.cons .pr55 .pr55
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 119 of the hub size 9 presentation. -/
def hole119 : Script :=
  (.split .fan2 3 5 true false .reducible (.split .hat 5 5 false false (.hubcap (.one 4 2 (.one 5 4
    (.one 6 4 (.one 7 5 (.one 8 4 (.two 0 1 6 (.two 2 3 5 .nil)))))))) (.split .fan1 5 5 true false
    .reducible (.split .spoke 0 6 false false (.hubcap (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5
    (.two 0 8 7 (.two 1 2 3 (.two 1 3 5 (.two 2 3 5 .nil))))))))) (.split .hat 0 5 true false
    .reducible (.split .hat 6 5 false false (.hubcap (.one 4 3 (.two 0 1 6 (.two 2 3 5 (.two 5 7 9
    (.two 6 8 7 .nil)))))) (.split .hat 7 6 true false .reducible (.split .fan1 5 6 true false
    .reducible (.split .hat 8 5 false false (.hubcap (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 4 (.one
    8 3 (.two 0 1 6 (.two 2 3 5 .nil)))))))) (.split .hat 0 6 true false .reducible (.split .hat 1
    5 false false (.hubcap (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.two 0 1 4 (.two 2 3
    5 .nil)))))))) (.split .hat 2 5 false false (.hubcap (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5
    (.one 8 4 (.two 0 3 6 (.two 1 2 3 .nil)))))))) (.hubcap (.one 0 2 (.one 1 3 (.one 2 1 (.one 3 3
    (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 .nil))))))))))))))))))))))

theorem hole119_ok :
    checkScript theRedpart theDruleFork [] c2holes goal119.1 goal119.2.1 goal119.2.2 hole119 =
      true := by
  decide +kernel

/-- Goal of hole 120 of the hub size 9 presentation. -/
def goal120 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr55
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 120 of the hub size 9 presentation. -/
def hole120 : Script :=
  .reducible

theorem hole120_ok :
    checkScript theRedpart theDruleFork [] c2holes goal120.1 goal120.2.1 goal120.2.2 hole120 =
      true := by
  decide +kernel

/-- Goal of hole 121 of the hub size 9 presentation. -/
def goal121 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 121 of the hub size 9 presentation. -/
def hole121 : Script :=
  (.hubcap (.one 4 3 (.one 6 4 (.one 7 5 (.two 0 1 6 (.two 2 3 4 (.two 5 8 8 .nil)))))))

theorem hole121_ok :
    checkScript theRedpart theDruleFork [] c2holes goal121.1 goal121.2.1 goal121.2.2 hole121 =
      true := by
  decide +kernel

/-- Goal of hole 122 of the hub size 9 presentation. -/
def goal122 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 122 of the hub size 9 presentation. -/
def hole122 : Script :=
  (.hubcap (.one 4 3 (.one 6 4 (.one 7 5 (.two 0 1 5 (.two 2 3 5 (.two 5 8 8 .nil)))))))

theorem hole122_ok :
    checkScript theRedpart theDruleFork [] c2holes goal122.1 goal122.2.1 goal122.2.2 hole122 =
      true := by
  decide +kernel

/-- Goal of hole 123 of the hub size 9 presentation. -/
def goal123 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 123 of the hub size 9 presentation. -/
def hole123 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 3 (.one 3 3 (.one 4 3 (.one 6 4 (.one 7 5 (.two 5 8 8
    .nil)))))))))

theorem hole123_ok :
    checkScript theRedpart theDruleFork [] c2holes goal123.1 goal123.2.1 goal123.2.2 hole123 =
      true := by
  decide +kernel

/-- Goal of hole 124 of the hub size 9 presentation. -/
def goal124 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr79 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 124 of the hub size 9 presentation. -/
def hole124 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 4 3 (.one 6 4 (.one 7 5 (.two 2 3 4 (.two 5 8 8 .nil))))))))

theorem hole124_ok :
    checkScript theRedpart theDruleFork [] c2holes goal124.1 goal124.2.1 goal124.2.2 hole124 =
      true := by
  decide +kernel

/-- Goal of hole 125 of the hub size 9 presentation. -/
def goal125 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr79 (.cons .pr55 .pr69
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 125 of the hub size 9 presentation. -/
def hole125 : Script :=
  (.hubcap (.one 0 4 (.one 3 2 (.one 4 3 (.one 6 4 (.one 7 5 (.two 1 2 4 (.two 5 8 8 .nil))))))))

theorem hole125_ok :
    checkScript theRedpart theDruleFork [] c2holes goal125.1 goal125.2.1 goal125.2.2 hole125 =
      true := by
  decide +kernel

/-- Goal of hole 126 of the hub size 9 presentation. -/
def goal126 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr55 .pr69
    (.cons .pr66 .pr69 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 126 of the hub size 9 presentation. -/
def hole126 : Script :=
  (.hubcap (.one 0 4 (.one 1 3 (.one 4 2 (.one 6 4 (.one 7 5 (.two 2 3 5 (.two 5 8 7 .nil))))))))

theorem hole126_ok :
    checkScript theRedpart theDruleFork [] c2holes goal126.1 goal126.2.1 goal126.2.2 hole126 =
      true := by
  decide +kernel

/-- Goal of hole 127 of the hub size 9 presentation. -/
def goal127 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr55 .pr69
    (.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 127 of the hub size 9 presentation. -/
def hole127 : Script :=
  (.split .fan1 5 5 true false .reducible (.split .hat 6 6 false false (.hubcap (.one 2 3 (.one 3 3
    (.one 4 3 (.one 5 3 (.one 7 5 (.two 0 1 6 (.two 6 8 7 .nil)))))))) (.split .fan1 5 6 true false
    .reducible (.split .hat 4 6 false false (.split .spoke 0 6 false false (.hubcap (.one 4 3 (.one
    6 4 (.one 7 5 (.two 0 1 5 (.two 2 3 5 (.two 5 8 8 .nil))))))) (.split .hat 0 5 true false
    .reducible (.split .hat 1 5 false false (.hubcap (.one 4 3 (.one 6 4 (.one 7 5 (.two 0 1 5
    (.two 2 3 5 (.two 5 8 8 .nil))))))) (.split .hat 2 5 true false (.hubcap (.one 1 3 (.one 4 3
    (.one 6 4 (.two 0 7 7 (.two 2 3 5 (.two 5 8 8 .nil))))))) (.split .hat 3 5 false false (.hubcap
    (.one 0 4 (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 3 (.one 6 4 (.one 7 5 (.two 5 8 8 .nil)))))))))
    (.split .hat 7 6 true false (.hubcap (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 3 (.two 0
    1 5 (.two 2 3 5 .nil)))))))) (.split .hat 6 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one 4
    3 (.one 5 3 (.one 6 3 (.one 7 5 (.one 8 4 (.two 2 3 5 .nil))))))))) (.split .hat 8 5 false
    false (.hubcap (.one 0 4 (.one 1 3 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 3 (.two 2 3
    5 .nil))))))))) (.hubcap (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 5 (.one 8 4 (.two 0 1 5 (.two 2
    3 5 .nil)))))))))))))))) (.split .fan1 2 5 true false .reducible (.split .fan1 3 5 true false
    .reducible (.split .spoke 0 6 false false (.hubcap (.one 2 3 (.one 3 3 (.one 4 3 (.one 6 4
    (.one 7 5 (.two 0 1 4 (.two 5 8 8 .nil)))))))) (.split .hat 0 5 true false .reducible (.split
    .hat 1 5 false false (.hubcap (.one 3 3 (.one 4 3 (.one 6 4 (.two 0 7 8 (.two 1 2 4 (.two 5 8 8
    .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 3 3 (.one 4 3 (.one 6 4 (.two 0 7 8
    (.two 1 2 4 (.two 5 8 8 .nil))))))) (.hubcap (.one 2 2 (.one 3 3 (.one 4 3 (.one 6 4 (.one 7 5
    (.two 0 1 5 (.two 5 8 8 .nil))))))))))))))))))

theorem hole127_ok :
    checkScript theRedpart theDruleFork [] c2holes goal127.1 goal127.2.1 goal127.2.2 hole127 =
      true := by
  decide +kernel

/-- Goal of hole 128 of the hub size 9 presentation. -/
def goal128 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 128 of the hub size 9 presentation. -/
def hole128 : Script :=
  (.similar 0 3 true)

theorem hole128_ok :
    checkScript theRedpart theDruleFork [] c2holes goal128.1 goal128.2.1 goal128.2.2 hole128 =
      true := by
  decide +kernel

/-- Goal of hole 129 of the hub size 9 presentation. -/
def goal129 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 129 of the hub size 9 presentation. -/
def hole129 : Script :=
  (.hubcap (.one 0 0 (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5 3 (.one 6 4 (.one 7 5 (.one 8
    4 .nil))))))))))

theorem hole129_ok :
    checkScript theRedpart theDruleFork [] c2holes goal129.1 goal129.2.1 goal129.2.2 hole129 =
      true := by
  decide +kernel

/-- Goal of hole 130 of the hub size 9 presentation. -/
def goal130 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 130 of the hub size 9 presentation. -/
def hole130 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5 3 (.one 6 4 (.one 7 5 (.one 8
    4 .nil))))))))))

theorem hole130_ok :
    checkScript theRedpart theDruleFork [] c2holes goal130.1 goal130.2.1 goal130.2.2 hole130 =
      true := by
  decide +kernel

/-- Goal of hole 131 of the hub size 9 presentation. -/
def goal131 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 131 of the hub size 9 presentation. -/
def hole131 : Script :=
  (.hubcap (.one 0 3 (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 0 (.one 5 3 (.one 6 4 (.one 7 5 (.one 8
    4 .nil))))))))))

theorem hole131_ok :
    checkScript theRedpart theDruleFork [] c2holes goal131.1 goal131.2.1 goal131.2.2 hole131 =
      true := by
  decide +kernel

/-- Goal of hole 132 of the hub size 9 presentation. -/
def goal132 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 132 of the hub size 9 presentation. -/
def hole132 : Script :=
  (.hubcap (.one 0 3 (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 5 (.one 8
    4 .nil))))))))))

theorem hole132_ok :
    checkScript theRedpart theDruleFork [] c2holes goal132.1 goal132.2.1 goal132.2.2 hole132 =
      true := by
  decide +kernel

/-- Goal of hole 133 of the hub size 9 presentation. -/
def goal133 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 133 of the hub size 9 presentation. -/
def hole133 : Script :=
  (.hubcap (.one 2 4 (.one 3 4 (.one 6 4 (.one 7 5 (.one 8 4 (.two 0 1 4 (.two 4 5 5 .nil))))))))

theorem hole133_ok :
    checkScript theRedpart theDruleFork [] c2holes goal133.1 goal133.2.1 goal133.2.2 hole133 =
      true := by
  decide +kernel

/-- The goals of the holes of part 3. -/
def part3Holes : List ScriptGoal :=
  [goal83, goal84, goal85, goal86, goal87, goal88, goal89, goal90, goal91, goal92, goal93, goal94,
    goal95, goal96, goal97, goal98, goal99, goal100, goal101, goal102, goal103, goal104, goal105,
    goal106, goal107, goal108, goal109, goal110, goal111, goal112, goal113, goal114, goal115,
    goal116, goal117, goal118, goal119, goal120, goal121, goal122, goal123, goal124, goal125,
    goal126, goal127, goal128, goal129, goal130, goal131, goal132, goal133]

theorem part3Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part3Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole83_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole84_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole85_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole86_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole87_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole88_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole89_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole90_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole91_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole92_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole93_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole94_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole95_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole96_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole97_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole98_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole99_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole100_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole101_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole102_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole103_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole104_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole105_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole106_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole107_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole108_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole109_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole110_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole111_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole112_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole113_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole114_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole115_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole116_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole117_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole118_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole119_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole120_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole121_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole122_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole123_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole124_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole125_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole126_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole127_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole128_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole129_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole130_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole131_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole132_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole133_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present9
