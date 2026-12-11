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
# Presentation for hub size 8, part 2

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the presentation script for hub size 8, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Goal of hole 43 of the hub size 8 presentation. -/
def goal43 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 43 of the hub size 8 presentation. -/
def hole43 : Script :=
  (.split .spoke 4 7 false false (.hubcap (.one 0 2 (.one 1 3 (.one 3 2 (.one 4 0 (.one 5 3 (.one 6
    4 (.two 2 7 6 .nil)))))))) (.split .spoke 4 6 true false (.hubcap (.one 0 2 (.one 1 2 (.one 3 0
    (.one 4 2 (.one 6 4 (.one 7 4 (.two 2 5 6 .nil)))))))) (.split .spoke 0 6 false false (.hubcap
    (.one 3 2 (.one 5 3 (.one 6 4 (.one 7 3 (.two 0 2 4 (.two 1 4 4 .nil))))))) (.hubcap (.one 0 2
    (.one 2 2 (.one 4 2 (.one 5 3 (.one 6 4 (.one 7 4 (.two 1 3 3 .nil)))))))))))

theorem hole43_ok :
    checkScript theRedpart theDruleFork [] c2holes goal43.1 goal43.2.1 goal43.2.2 hole43 =
      true := by
  decide +kernel

/-- Goal of hole 44 of the hub size 8 presentation. -/
def goal44 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 44 of the hub size 8 presentation. -/
def hole44 : Script :=
  (.hubcapCut (.one 1 1 (.one 2 0 (.one 3 1 (.one 5 4 (.one 6 5 (.one 7 4 (.two 0 4 5 .nil)))))))
    [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 3) (.node (.hole 4) (.node (.hole 5)
    (.node (.hole 6) (.node (.hole 7) (.node (.hole 8) (.node (.hole 9) (.node (.hole 10) (.node
    (.hole 11) (.node (.hole 12) (.node (.hole 13) (.node (.hole 14) (.node (.hole 15) (.node
    (.hole 16) (.hole 17)))))))))))))))])

theorem hole44_ok :
    checkScript theRedpart theDruleFork [] c2holes goal44.1 goal44.2.1 goal44.2.2 hole44 =
      true := by
  decide +kernel

/-- Goal of hole 45 of the hub size 8 presentation. -/
def goal45 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 45 of the hub size 8 presentation. -/
def hole45 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 0 (.one 1 2 (.one 5 4 (.one 6 5 (.two 2 3 3 (.two
    4 7 6 .nil))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 0 (.one 1 0 (.one 2 4 (.one 3
    1 (.one 5 4 (.one 6 5 (.two 4 7 6 .nil)))))))) (.split .spoke 3 6 false false (.hubcap (.one 0
    0 (.one 3 2 (.one 5 4 (.one 6 5 (.two 1 2 3 (.two 4 7 6 .nil))))))) (.split .spoke 4 6 false
    false (.hubcap (.one 0 0 (.one 1 2 (.one 4 2 (.one 6 5 (.two 2 3 4 (.two 5 7 7 .nil)))))))
    (.hubcap (.one 0 0 (.one 2 3 (.one 5 4 (.one 6 5 (.two 1 3 2 (.two 4 7 6 .nil)))))))))))

theorem hole45_ok :
    checkScript theRedpart theDruleFork [] c2holes goal45.1 goal45.2.1 goal45.2.2 hole45 =
      true := by
  decide +kernel

/-- Goal of hole 46 of the hub size 8 presentation. -/
def goal46 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 46 of the hub size 8 presentation. -/
def hole46 : Script :=
  (.similar 0 3 true)

theorem hole46_ok :
    checkScript theRedpart theDruleFork [] c2holes goal46.1 goal46.2.1 goal46.2.2 hole46 =
      true := by
  decide +kernel

/-- Goal of hole 47 of the hub size 8 presentation. -/
def goal47 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr69 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 47 of the hub size 8 presentation. -/
def hole47 : Script :=
  .reducible

theorem hole47_ok :
    checkScript theRedpart theDruleFork [] c2holes goal47.1 goal47.2.1 goal47.2.2 hole47 =
      true := by
  decide +kernel

/-- Goal of hole 48 of the hub size 8 presentation. -/
def goal48 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr79 .pr55 (.cons .pr67 .pr59 (.cons .pr89 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 48 of the hub size 8 presentation. -/
def hole48 : Script :=
  (.hubcap (.one 2 0 (.one 3 0 (.one 4 3 (.one 5 4 (.one 6 5 (.one 7 4 (.two 0 1 4 .nil))))))))

theorem hole48_ok :
    checkScript theRedpart theDruleFork [] c2holes goal48.1 goal48.2.1 goal48.2.2 hole48 =
      true := by
  decide +kernel

/-- Goal of hole 49 of the hub size 8 presentation. -/
def goal49 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr79 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr79 (.cons .pr79 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 49 of the hub size 8 presentation. -/
def hole49 : Script :=
  (.hubcap (.one 5 4 (.one 6 5 (.two 0 1 2 (.two 2 3 3 (.two 4 7 6 .nil))))))

theorem hole49_ok :
    checkScript theRedpart theDruleFork [] c2holes goal49.1 goal49.2.1 goal49.2.2 hole49 =
      true := by
  decide +kernel

/-- Goal of hole 50 of the hub size 8 presentation. -/
def goal50 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr56 (.cons .pr79 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 50 of the hub size 8 presentation. -/
def hole50 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 1 2 (.one 4 2 (.one 7 4 (.two 0 6 6 (.two 2 3 3
    (.two 2 5 5 (.two 3 5 5 .nil)))))))) (.split .fan1 0 6 true false .reducible (.split .spoke 1 7
    false false (.hubcap (.one 0 3 (.one 1 0 (.one 4 2 (.one 6 5 (.one 7 4 (.two 2 3 3 (.two 2 5 5
    (.two 3 5 5 .nil))))))))) (.split .fan1 1 5 true false .reducible (.split .spoke 3 6 false
    false (.hubcap (.one 0 3 (.one 1 1 (.one 2 0 (.one 4 2 (.one 6 5 (.one 7 4 (.two 3 5 5
    .nil)))))))) (.split .hat 4 5 true false .reducible (.split .spoke 4 6 false false (.hubcap
    (.one 0 3 (.one 1 1 (.one 5 3 (.one 7 4 (.two 2 3 3 (.two 4 6 6 .nil))))))) (.split .spoke 2 6
    false false (.hubcap (.one 0 3 (.one 1 1 (.one 3 0 (.one 4 2 (.one 6 5 (.one 7 4 (.two 2 5 5
    .nil)))))))) (.split .hat 2 5 true false .reducible (.split .hat 3 5 false false (.hubcap (.one
    0 3 (.one 1 1 (.one 2 0 (.one 3 0 (.one 4 2 (.one 5 4 (.one 6 5 (.one 7 4 .nil)))))))))
    (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 2 (.one 5 3 (.one 7 4 (.two 4 6 6
    .nil))))))))))))))))))

theorem hole50_ok :
    checkScript theRedpart theDruleFork [] c2holes goal50.1 goal50.2.1 goal50.2.2 hole50 =
      true := by
  decide +kernel

/-- Goal of hole 51 of the hub size 8 presentation. -/
def goal51 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr56 (.cons .pr79 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 51 of the hub size 8 presentation. -/
def hole51 : Script :=
  (.split .hat 5 5 true false .reducible (.split .hat 7 6 true false .reducible (.split .hat 4 5
    true false (.similar 0 3 true) (.split .spoke 1 7 false false (.hubcap (.one 0 2 (.one 1 0
    (.one 2 2 (.one 5 4 (.one 6 5 (.one 7 4 (.two 3 4 3 .nil)))))))) (.split .fan1 1 5 true false
    .reducible (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 3 0 (.one 5 4
    (.one 6 5 (.one 7 4 (.two 2 4 4 .nil)))))))) (.hubcap (.one 0 2 (.one 5 4 (.one 6 5 (.two 1 7 5
    (.two 2 3 3 (.two 2 4 3 (.two 3 4 3 .nil))))))))))))))

theorem hole51_ok :
    checkScript theRedpart theDruleFork [] c2holes goal51.1 goal51.2.1 goal51.2.2 hole51 =
      true := by
  decide +kernel

/-- Goal of hole 52 of the hub size 8 presentation. -/
def goal52 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr69 .pr69 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr55
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 52 of the hub size 8 presentation. -/
def hole52 : Script :=
  (.similar 0 3 true)

theorem hole52_ok :
    checkScript theRedpart theDruleFork [] c2holes goal52.1 goal52.2.1 goal52.2.2 hole52 =
      true := by
  decide +kernel

/-- Goal of hole 53 of the hub size 8 presentation. -/
def goal53 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr69 .pr69 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr69
    (.cons .pr55 .pr55 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 53 of the hub size 8 presentation. -/
def hole53 : Script :=
  .reducible

theorem hole53_ok :
    checkScript theRedpart theDruleFork [] c2holes goal53.1 goal53.2.1 goal53.2.2 hole53 =
      true := by
  decide +kernel

/-- Goal of hole 54 of the hub size 8 presentation. -/
def goal54 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr56 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr69 .pr69 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr69
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr55 .pr56 .nil)))))))))

/-- Hole 54 of the hub size 8 presentation. -/
def hole54 : Script :=
  .reducible

theorem hole54_ok :
    checkScript theRedpart theDruleFork [] c2holes goal54.1 goal54.2.1 goal54.2.2 hole54 =
      true := by
  decide +kernel

/-- Goal of hole 55 of the hub size 8 presentation. -/
def goal55 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr89 .pr69 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr69
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 55 of the hub size 8 presentation. -/
def hole55 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 5 4 (.one 6 5 (.one 7 4 (.two 3 4 3 .nil))))))))

theorem hole55_ok :
    checkScript theRedpart theDruleFork [] c2holes goal55.1 goal55.2.1 goal55.2.2 hole55 =
      true := by
  decide +kernel

/-- Goal of hole 56 of the hub size 8 presentation. -/
def goal56 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr79 .pr59 (.cons .pr67 .pr69
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 56 of the hub size 8 presentation. -/
def hole56 : Script :=
  (.hubcap (.one 0 2 (.one 5 4 (.one 6 5 (.two 3 4 3 (.two 1 2 3 (.two 1 7 5 (.two 2 7 5
    .nil))))))))

theorem hole56_ok :
    checkScript theRedpart theDruleFork [] c2holes goal56.1 goal56.2.1 goal56.2.2 hole56 =
      true := by
  decide +kernel

/-- Goal of hole 57 of the hub size 8 presentation. -/
def goal57 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr69
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 57 of the hub size 8 presentation. -/
def hole57 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 3 0 (.one 5 4 (.one 6 5 (.one 7
    3 (.two 2 4 6 .nil)))))))) (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2
    2 (.one 3 0 (.one 4 3 (.one 5 4 (.one 6 5 (.one 7 4 .nil))))))))) (.split .spoke 4 6 false
    false (.hubcap (.one 0 2 (.one 1 0 (.one 2 4 (.one 3 0 (.one 4 1 (.one 5 4 (.one 6 5 (.one 7 4
    .nil))))))))) (.hubcap (.one 0 2 (.one 1 0 (.one 3 0 (.one 4 3 (.one 5 4 (.one 6 5 (.two 2 7 6
    .nil)))))))))))

theorem hole57_ok :
    checkScript theRedpart theDruleFork [] c2holes goal57.1 goal57.2.1 goal57.2.2 hole57 =
      true := by
  decide +kernel

/-- Goal of hole 58 of the hub size 8 presentation. -/
def goal58 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr69
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 58 of the hub size 8 presentation. -/
def hole58 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.one 5 4 (.one 6 5 (.two 1 7 5 (.two 2 3 3
    (.two 2 4 3 (.two 3 4 3 .nil)))))))) (.split .hat 2 6 false false (.hubcap (.one 0 2 (.one 1 0
    (.one 2 2 (.one 5 4 (.one 6 5 (.one 7 4 (.two 3 4 3 .nil)))))))) (.split .hat 3 5 false false
    (.hubcap (.one 0 2 (.one 5 4 (.one 6 5 (.two 3 4 3 (.two 1 2 3 (.two 1 7 5 (.two 2 7 5
    .nil)))))))) (.split .spoke 4 6 true false (.hubcap (.one 0 2 (.one 1 1 (.one 3 1 (.one 4 1
    (.one 5 4 (.one 6 5 (.two 2 7 6 .nil)))))))) (.split .spoke 0 6 true false (.hubcap (.one 0 2
    (.one 1 1 (.one 3 1 (.one 4 1 (.one 5 4 (.one 6 5 (.two 2 7 6 .nil)))))))) (.split .hat 2 5
    false false (.hubcap (.one 0 2 (.one 1 2 (.one 4 1 (.one 5 4 (.one 6 5 (.one 7 3 (.two 2 3 3
    .nil)))))))) (.hubcap (.one 0 2 (.one 1 1 (.one 2 3 (.one 3 1 (.one 4 1 (.one 5 4 (.one 6 5
    (.one 7 3 .nil)))))))))))))))

theorem hole58_ok :
    checkScript theRedpart theDruleFork [] c2holes goal58.1 goal58.2.1 goal58.2.2 hole58 =
      true := by
  decide +kernel

/-- Goal of hole 59 of the hub size 8 presentation. -/
def goal59 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59
    (.cons .pr69 .pr69 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 59 of the hub size 8 presentation. -/
def hole59 : Script :=
  (.split .hat 7 5 true false (.similar 0 3 true) (.split .spoke 3 6 false false (.hubcap (.one 0 2
    (.one 1 2 (.one 4 2 (.one 6 4 (.two 2 7 5 (.two 3 5 5 .nil))))))) (.split .spoke 4 6 false
    false (.hubcap (.one 0 2 (.one 4 2 (.one 5 3 (.one 6 4 (.two 1 7 5 (.two 2 3 4 .nil)))))))
    (.split .spoke 0 6 false false (.hubcap (.one 0 2 (.one 4 2 (.one 6 4 (.one 7 3 (.two 1 2 4
    (.two 3 5 5 .nil))))))) (.hubcap (.one 0 2 (.one 4 2 (.one 6 4 (.one 7 4 (.two 1 2 3 (.two 3 5
    5 .nil)))))))))))

theorem hole59_ok :
    checkScript theRedpart theDruleFork [] c2holes goal59.1 goal59.2.1 goal59.2.2 hole59 =
      true := by
  decide +kernel

/-- Goal of hole 60 of the hub size 8 presentation. -/
def goal60 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 60 of the hub size 8 presentation. -/
def hole60 : Script :=
  (.similar 0 1 false)

theorem hole60_ok :
    checkScript theRedpart theDruleFork [] c2holes goal60.1 goal60.2.1 goal60.2.2 hole60 =
      true := by
  decide +kernel

/-- Goal of hole 61 of the hub size 8 presentation. -/
def goal61 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 61 of the hub size 8 presentation. -/
def hole61 : Script :=
  (.similar 0 5 false)

theorem hole61_ok :
    checkScript theRedpart theDruleFork [] c2holes goal61.1 goal61.2.1 goal61.2.2 hole61 =
      true := by
  decide +kernel

/-- Goal of hole 62 of the hub size 8 presentation. -/
def goal62 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 62 of the hub size 8 presentation. -/
def hole62 : Script :=
  .reducible

theorem hole62_ok :
    checkScript theRedpart theDruleFork [] c2holes goal62.1 goal62.2.1 goal62.2.2 hole62 =
      true := by
  decide +kernel

/-- Goal of hole 63 of the hub size 8 presentation. -/
def goal63 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 63 of the hub size 8 presentation. -/
def hole63 : Script :=
  (.split .spoke 2 6 true false .reducible (.split .hat 4 5 true false .reducible (.split .hat 1 5
    false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4
    (.one 7 4 .nil))))))))) (.split .fan1 0 5 true false .reducible (.split .hat 2 5 true false
    (.hubcap (.one 1 3 (.one 2 (-1) (.one 3 3 (.one 4 3 (.one 5 0 (.one 7 4 (.two 0 6 8
    .nil)))))))) (.split .hat 6 5 true false (.hubcap (.one 0 4 (.one 1 3 (.one 2 (-1) (.one 3 3
    (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4 .nil))))))))) (.split .hat 7 5 false false (.hubcap
    (.one 0 4 (.one 1 3 (.one 2 (-1) (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4
    .nil))))))))) (.hubcap (.one 0 5 (.one 1 3 (.one 2 (-1) (.one 3 3 (.one 4 3 (.one 5 (-1) (.one
    6 4 (.one 7 4 .nil))))))))))))))))

theorem hole63_ok :
    checkScript theRedpart theDruleFork [] c2holes goal63.1 goal63.2.1 goal63.2.2 hole63 =
      true := by
  decide +kernel

/-- Goal of hole 64 of the hub size 8 presentation. -/
def goal64 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 64 of the hub size 8 presentation. -/
def hole64 : Script :=
  (.similar 0 5 true)

theorem hole64_ok :
    checkScript theRedpart theDruleFork [] c2holes goal64.1 goal64.2.1 goal64.2.2 hole64 =
      true := by
  decide +kernel

/-- Goal of hole 65 of the hub size 8 presentation. -/
def goal65 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 65 of the hub size 8 presentation. -/
def hole65 : Script :=
  (.hubcap (.one 1 2 (.one 3 3 (.one 4 3 (.one 5 0 (.two 0 6 5 (.two 2 7 7 .nil)))))))

theorem hole65_ok :
    checkScript theRedpart theDruleFork [] c2holes goal65.1 goal65.2.1 goal65.2.2 hole65 =
      true := by
  decide +kernel

/-- Goal of hole 66 of the hub size 8 presentation. -/
def goal66 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 66 of the hub size 8 presentation. -/
def hole66 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4
    .nil)))))))))

theorem hole66_ok :
    checkScript theRedpart theDruleFork [] c2holes goal66.1 goal66.2.1 goal66.2.2 hole66 =
      true := by
  decide +kernel

/-- Goal of hole 67 of the hub size 8 presentation. -/
def goal67 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 67 of the hub size 8 presentation. -/
def hole67 : Script :=
  (.hubcap (.one 1 2 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3 (.two 0 2 6 .nil))))))))

theorem hole67_ok :
    checkScript theRedpart theDruleFork [] c2holes goal67.1 goal67.2.1 goal67.2.2 hole67 =
      true := by
  decide +kernel

/-- Goal of hole 68 of the hub size 8 presentation. -/
def goal68 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 68 of the hub size 8 presentation. -/
def hole68 : Script :=
  (.hubcap (.one 1 2 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3 (.two 0 2 6 .nil))))))))

theorem hole68_ok :
    checkScript theRedpart theDruleFork [] c2holes goal68.1 goal68.2.1 goal68.2.2 hole68 =
      true := by
  decide +kernel

/-- Goal of hole 69 of the hub size 8 presentation. -/
def goal69 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 69 of the hub size 8 presentation. -/
def hole69 : Script :=
  (.hubcap (.one 1 2 (.one 3 3 (.one 4 3 (.one 5 (-1) (.one 6 4 (.one 7 4 (.two 0 2 5 .nil))))))))

theorem hole69_ok :
    checkScript theRedpart theDruleFork [] c2holes goal69.1 goal69.2.1 goal69.2.2 hole69 =
      true := by
  decide +kernel

/-- Goal of hole 70 of the hub size 8 presentation. -/
def goal70 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 70 of the hub size 8 presentation. -/
def hole70 : Script :=
  (.split .hat 7 5 false false (.similar 0 5 true) (.split .hat 3 5 true false .reducible (.split
    .hat 5 5 true false .reducible (.split .hat 6 5 true false .reducible (.split .hat 0 5 true
    false .reducible (.hubcap (.one 1 2 (.one 3 4 (.one 4 4 (.one 5 (-1) (.one 6 4 (.one 7 4 (.two
    0 2 3 .nil)))))))))))))

theorem hole70_ok :
    checkScript theRedpart theDruleFork [] c2holes goal70.1 goal70.2.1 goal70.2.2 hole70 =
      true := by
  decide +kernel

/-- Goal of hole 71 of the hub size 8 presentation. -/
def goal71 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr56 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr56 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 71 of the hub size 8 presentation. -/
def hole71 : Script :=
  .reducible

theorem hole71_ok :
    checkScript theRedpart theDruleFork [] c2holes goal71.1 goal71.2.1 goal71.2.2 hole71 =
      true := by
  decide +kernel

/-- Goal of hole 72 of the hub size 8 presentation. -/
def goal72 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr79 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 72 of the hub size 8 presentation. -/
def hole72 : Script :=
  (.hubcap (.one 0 0 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 (.two 1 2 5 .nil))))))))

theorem hole72_ok :
    checkScript theRedpart theDruleFork [] c2holes goal72.1 goal72.2.1 goal72.2.2 hole72 =
      true := by
  decide +kernel

/-- Goal of hole 73 of the hub size 8 presentation. -/
def goal73 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr89 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr79 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 73 of the hub size 8 presentation. -/
def hole73 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4
    .nil)))))))))

theorem hole73_ok :
    checkScript theRedpart theDruleFork [] c2holes goal73.1 goal73.2.1 goal73.2.2 hole73 =
      true := by
  decide +kernel

/-- Goal of hole 74 of the hub size 8 presentation. -/
def goal74 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr79 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 74 of the hub size 8 presentation. -/
def hole74 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4
    .nil)))))))))

theorem hole74_ok :
    checkScript theRedpart theDruleFork [] c2holes goal74.1 goal74.2.1 goal74.2.2 hole74 =
      true := by
  decide +kernel

/-- Goal of hole 75 of the hub size 8 presentation. -/
def goal75 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr67 .pr59
    (.cons .pr77 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr79 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 75 of the hub size 8 presentation. -/
def hole75 : Script :=
  (.hubcap (.one 1 0 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 (.two 0 2 6 .nil))))))))

theorem hole75_ok :
    checkScript theRedpart theDruleFork [] c2holes goal75.1 goal75.2.1 goal75.2.2 hole75 =
      true := by
  decide +kernel

/-- Goal of hole 76 of the hub size 8 presentation. -/
def goal76 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr67 .pr59
    (.cons .pr77 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr79 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 76 of the hub size 8 presentation. -/
def hole76 : Script :=
  (.split .spoke 1 6 true false (.hubcap (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3 (.two 0
    1 5 (.two 0 2 7 (.two 1 2 5 .nil))))))))) (.split .hat 1 6 false false (.hubcap (.one 0 3 (.one
    1 0 (.one 2 3 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 1 5
    true false (.hubcap (.one 0 3 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 (.two 1 2 3
    .nil)))))))) (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 2 (.one 3 3
    (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 6 5 true false (.hubcap
    (.one 0 2 (.one 1 1 (.one 2 3 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4 .nil)))))))))
    (.split .hat 7 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 3 (.one 3 3 (.one 4 3 (.one 5
    0 (.one 6 3 (.one 7 4 .nil))))))))) (.hubcap (.one 0 3 (.one 1 1 (.one 2 3 (.one 3 3 (.one 4 3
    (.one 5 (-1) (.one 6 4 (.one 7 4 .nil)))))))))))))))

theorem hole76_ok :
    checkScript theRedpart theDruleFork [] c2holes goal76.1 goal76.2.1 goal76.2.2 hole76 =
      true := by
  decide +kernel

/-- Goal of hole 77 of the hub size 8 presentation. -/
def goal77 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr79 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 77 of the hub size 8 presentation. -/
def hole77 : Script :=
  (.split .fan1 2 5 true false .reducible (.split .spoke 1 6 false false (.split .hat 6 5 true
    false (.hubcap (.one 2 2 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4 (.two 0 1 4
    .nil)))))))) (.split .hat 7 5 false false (.hubcap (.one 2 2 (.one 3 4 (.one 4 3 (.one 5 0
    (.one 6 3 (.one 7 4 (.two 0 1 4 .nil)))))))) (.hubcap (.one 2 2 (.one 3 4 (.one 4 3 (.one 5
    (-1) (.one 6 4 (.one 7 4 (.two 0 1 4 .nil)))))))))) (.split .spoke 0 6 true false .reducible
    (.split .hat 0 5 true false .reducible (.split .hat 1 5 false false (.hubcap (.one 0 0 (.one 3
    4 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 (.two 1 2 5 .nil)))))))) (.hubcap (.one 0 2 (.one 1 2
    (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3 .nil))))))))))))))

theorem hole77_ok :
    checkScript theRedpart theDruleFork [] c2holes goal77.1 goal77.2.1 goal77.2.2 hole77 =
      true := by
  decide +kernel

/-- Goal of hole 78 of the hub size 8 presentation. -/
def goal78 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr55 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 78 of the hub size 8 presentation. -/
def hole78 : Script :=
  (.similar 0 5 true)

theorem hole78_ok :
    checkScript theRedpart theDruleFork [] c2holes goal78.1 goal78.2.1 goal78.2.2 hole78 =
      true := by
  decide +kernel

/-- Goal of hole 79 of the hub size 8 presentation. -/
def goal79 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr55 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 79 of the hub size 8 presentation. -/
def hole79 : Script :=
  (.split .spoke 5 7 true false .reducible (.split .hat 4 6 true false .reducible (.split .spoke 0
    6 false false (.hubcap (.one 1 2 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 (.two 0 2 4
    .nil)))))))) (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 3 3 (.one 4 3 (.one 5 0
    (.one 6 4 (.one 7 4 (.two 1 2 3 .nil)))))))) (.split .spoke 2 7 false false (.hubcap (.one 0 4
    (.one 1 2 (.one 2 0 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 .nil))))))))) (.split
    .spoke 2 6 true false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 3 (.one 4 3 (.one 5 0
    (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 1 5 false false (.hubcap (.one 3 3 (.one 4 3
    (.one 5 0 (.one 7 4 (.two 0 1 4 (.two 2 6 6 .nil))))))) (.split .hat 2 5 false false (.hubcap
    (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 .nil)))))))))
    (.split .fan1 1 6 true false .reducible (.split .hat 3 6 true false (.hubcap (.one 3 3 (.one 4
    3 (.one 5 0 (.one 7 4 (.two 0 1 5 (.two 2 6 5 .nil))))))) (.split .hat 6 5 true false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3 .nil)))))))))
    (.split .hat 7 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 3 (.one 4 3 (.one 5
    0 (.one 6 3 (.one 7 3 .nil))))))))) (.hubcap (.one 2 2 (.one 3 3 (.one 4 3 (.one 5 (-1) (.one 6
    4 (.one 7 4 (.two 0 1 5 .nil))))))))))))))))))))

theorem hole79_ok :
    checkScript theRedpart theDruleFork [] c2holes goal79.1 goal79.2.1 goal79.2.2 hole79 =
      true := by
  decide +kernel

/-- Goal of hole 80 of the hub size 8 presentation. -/
def goal80 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 80 of the hub size 8 presentation. -/
def hole80 : Script :=
  (.similar 0 5 true)

theorem hole80_ok :
    checkScript theRedpart theDruleFork [] c2holes goal80.1 goal80.2.1 goal80.2.2 hole80 =
      true := by
  decide +kernel

/-- Goal of hole 81 of the hub size 8 presentation. -/
def goal81 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 81 of the hub size 8 presentation. -/
def hole81 : Script :=
  (.split .spoke 1 7 false false (.hubcap (.one 0 0 (.one 1 0 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5
    0 (.one 6 4 (.one 7 4 .nil))))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 0 (.one 1 0
    (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 0 (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 2 5
    false false (.hubcap (.one 0 0 (.one 3 4 (.one 4 4 (.one 5 0 (.one 6 4 (.one 7 4 (.two 1 2 4
    .nil)))))))) (.split .hat 3 6 false false (.hubcap (.one 0 0 (.one 3 4 (.one 4 4 (.one 5 0
    (.one 6 4 (.one 7 4 (.two 1 2 4 .nil)))))))) (.split .fan1 2 6 true false .reducible (.split
    .hat 4 5 false false (.hubcap (.one 0 0 (.one 1 2 (.one 2 4 (.one 3 3 (.one 4 3 (.one 5 0 (.one
    6 4 (.one 7 4 .nil))))))))) (.split .hat 7 5 false false (.hubcap (.one 0 0 (.one 1 2 (.one 2 4
    (.one 3 4 (.one 4 4 (.one 5 (-1) (.one 6 3 (.one 7 3 .nil))))))))) (.hubcap (.one 0 0 (.one 3 4
    (.one 4 4 (.one 5 (-1) (.one 6 4 (.one 7 4 (.two 1 2 5 .nil)))))))))))))))

theorem hole81_ok :
    checkScript theRedpart theDruleFork [] c2holes goal81.1 goal81.2.1 goal81.2.2 hole81 =
      true := by
  decide +kernel

/-- Goal of hole 82 of the hub size 8 presentation. -/
def goal82 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr69 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59
    (.cons .pr79 .pr69 (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 82 of the hub size 8 presentation. -/
def hole82 : Script :=
  (.similar 0 5 true)

theorem hole82_ok :
    checkScript theRedpart theDruleFork [] c2holes goal82.1 goal82.2.1 goal82.2.2 hole82 =
      true := by
  decide +kernel

/-- Goal of hole 83 of the hub size 8 presentation. -/
def goal83 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59
    (.cons .pr79 .pr69 (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 83 of the hub size 8 presentation. -/
def hole83 : Script :=
  (.split .hat 3 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 1 (.one 3 4 (.one 4 4 (.one 5 0
    (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 4 5 false false (.hubcap (.one 0 3 (.one 1 0
    (.one 2 2 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 7 5
    false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 (-1) (.one 6 3
    (.one 7 3 .nil))))))))) (.hubcap (.one 1 0 (.one 3 4 (.one 4 4 (.one 5 (-1) (.one 6 4 (.one 7 4
    (.two 0 2 5 .nil)))))))))))

theorem hole83_ok :
    checkScript theRedpart theDruleFork [] c2holes goal83.1 goal83.2.1 goal83.2.2 hole83 =
      true := by
  decide +kernel

/-- Goal of hole 84 of the hub size 8 presentation. -/
def goal84 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr79
    (.cons .pr79 .pr69 (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 84 of the hub size 8 presentation. -/
def hole84 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 1 2 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7
    4 (.two 0 2 4 .nil)))))))) (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 3 3 (.one 4
    3 (.one 5 0 (.one 6 4 (.one 7 4 (.two 1 2 3 .nil)))))))) (.split .spoke 2 6 true false (.hubcap
    (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 .nil)))))))))
    (.split .hat 1 5 false false (.hubcap (.one 3 3 (.one 4 3 (.one 5 0 (.one 7 4 (.two 0 1 4 (.two
    2 6 6 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 3
    (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 .nil))))))))) (.split .fan1 1 6 true false .reducible
    (.split .hat 3 6 true false (.hubcap (.one 3 3 (.one 4 3 (.one 5 0 (.one 7 4 (.two 0 1 5 (.two
    2 6 5 .nil))))))) (.split .hat 7 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 3
    (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3 .nil))))))))) (.hubcap (.one 2 2 (.one 3 3 (.one 4 3
    (.one 5 (-1) (.one 6 4 (.one 7 4 (.two 0 1 5 .nil))))))))))))))))

theorem hole84_ok :
    checkScript theRedpart theDruleFork [] c2holes goal84.1 goal84.2.1 goal84.2.2 hole84 =
      true := by
  decide +kernel

/-- Goal of hole 85 of the hub size 8 presentation. -/
def goal85 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79 .nil)))))))), (.cons .pr67 .pr69
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr56 (.cons .pr79 .pr69
    (.cons .pr55 .pr69 (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 85 of the hub size 8 presentation. -/
def hole85 : Script :=
  (.similar 0 5 true)

theorem hole85_ok :
    checkScript theRedpart theDruleFork [] c2holes goal85.1 goal85.2.1 goal85.2.2 hole85 =
      true := by
  decide +kernel

/-- Goal of hole 86 of the hub size 8 presentation. -/
def goal86 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr69
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr66 (.cons .pr79 .pr69
    (.cons .pr55 .pr69 (.cons .pr55 .pr56 .nil)))))))))

/-- Hole 86 of the hub size 8 presentation. -/
def hole86 : Script :=
  (.split .spoke 0 6 false false (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one
    2 2 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 .nil))))))))) (.split .spoke 2 6 false
    false (.hubcap (.one 0 3 (.one 1 0 (.one 2 3 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4
    .nil))))))))) (.split .hat 1 5 false false (.hubcap (.one 0 0 (.one 1 2 (.one 2 4 (.one 3 3
    (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 .nil))))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 3
    (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3 .nil)))))))))))) (.split .hat 1 6 false false
    (.hubcap (.one 0 3 (.one 3 3 (.one 4 3 (.one 5 0 (.two 1 6 5 (.two 2 7 6 .nil))))))) (.split
    .hat 7 5 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 2 (.one 3 3 (.one 4 3 (.one 5 0 (.one
    6 3 (.one 7 3 .nil))))))))) (.hubcap (.one 2 2 (.one 3 3 (.one 4 3 (.one 5 (-1) (.one 6 4 (.one
    7 4 (.two 0 1 5 .nil)))))))))))

theorem hole86_ok :
    checkScript theRedpart theDruleFork [] c2holes goal86.1 goal86.2.1 goal86.2.2 hole86 =
      true := by
  decide +kernel

/-- Goal of hole 87 of the hub size 8 presentation. -/
def goal87 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr69 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr69
    (.cons .pr55 .pr56 .nil)))))))))

/-- Hole 87 of the hub size 8 presentation. -/
def hole87 : Script :=
  (.split .hat 7 5 false false (.similar 0 5 true) (.split .spoke 1 6 true false (.split .hat 1 5
    true false (.hubcap (.one 3 4 (.one 4 4 (.one 5 (-1) (.one 6 4 (.one 7 4 (.two 0 1 5 (.two 0 2
    4 (.two 1 2 2 .nil))))))))) (.split .spoke 0 6 false false (.hubcap (.one 3 4 (.one 4 4 (.one 5
    (-1) (.one 6 4 (.one 7 4 (.two 0 1 2 (.two 0 2 4 (.two 1 2 5 .nil))))))))) (.hubcap (.one 1 1
    (.one 3 4 (.one 4 4 (.one 5 (-1) (.one 6 4 (.one 7 4 (.two 0 2 4 .nil)))))))))) (.split .spoke
    0 6 false false (.hubcap (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 (-1) (.one 6 4 (.one 7 4 (.two 0
    1 2 .nil)))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 3 4 (.one 4 4 (.one 5
    (-1) (.one 6 4 (.one 7 4 (.two 1 2 2 .nil)))))))) (.hubcap (.one 1 1 (.one 3 4 (.one 4 4 (.one
    5 (-1) (.one 6 4 (.one 7 4 (.two 0 2 4 .nil))))))))))))

theorem hole87_ok :
    checkScript theRedpart theDruleFork [] c2holes goal87.1 goal87.2.1 goal87.2.2 hole87 =
      true := by
  decide +kernel

/-- Goal of hole 88 of the hub size 8 presentation. -/
def goal88 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 88 of the hub size 8 presentation. -/
def hole88 : Script :=
  (.similar 0 4 false)

theorem hole88_ok :
    checkScript theRedpart theDruleFork [] c2holes goal88.1 goal88.2.1 goal88.2.2 hole88 =
      true := by
  decide +kernel

/-- Goal of hole 89 of the hub size 8 presentation. -/
def goal89 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr55 (.cons .pr55 .pr55 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 89 of the hub size 8 presentation. -/
def hole89 : Script :=
  .reducible

theorem hole89_ok :
    checkScript theRedpart theDruleFork [] c2holes goal89.1 goal89.2.1 goal89.2.2 hole89 =
      true := by
  decide +kernel

/-- Goal of hole 90 of the hub size 8 presentation. -/
def goal90 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr69 .pr55 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 90 of the hub size 8 presentation. -/
def hole90 : Script :=
  .reducible

theorem hole90_ok :
    checkScript theRedpart theDruleFork [] c2holes goal90.1 goal90.2.1 goal90.2.2 hole90 =
      true := by
  decide +kernel

/-- Goal of hole 91 of the hub size 8 presentation. -/
def goal91 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 91 of the hub size 8 presentation. -/
def hole91 : Script :=
  (.split .hat 7 6 true false .reducible (.split .spoke 1 6 false false (.hubcap (.one 2 4 (.one 3
    4 (.one 6 4 (.one 7 3 (.two 0 1 2 (.two 4 5 3 .nil))))))) (.split .spoke 4 6 false false
    (.hubcap (.one 0 0 (.one 1 3 (.one 2 4 (.one 3 4 (.one 6 4 (.one 7 3 (.two 4 5 2 .nil))))))))
    (.hubcap (.one 0 0 (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3
    .nil))))))))))))

theorem hole91_ok :
    checkScript theRedpart theDruleFork [] c2holes goal91.1 goal91.2.1 goal91.2.2 hole91 =
      true := by
  decide +kernel

/-- The goals of the holes of part 2. -/
def part2Holes : List ScriptGoal :=
  [goal43, goal44, goal45, goal46, goal47, goal48, goal49, goal50, goal51, goal52, goal53, goal54,
    goal55, goal56, goal57, goal58, goal59, goal60, goal61, goal62, goal63, goal64, goal65, goal66,
    goal67, goal68, goal69, goal70, goal71, goal72, goal73, goal74, goal75, goal76, goal77, goal78,
    goal79, goal80, goal81, goal82, goal83, goal84, goal85, goal86, goal87, goal88, goal89, goal90,
    goal91]

theorem part2Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part2Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole43_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole44_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole45_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole46_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole47_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole48_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole49_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole50_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole51_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole52_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole53_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole54_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole55_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole56_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole57_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole58_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole59_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole60_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole61_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole62_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole63_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole64_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole65_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole66_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole67_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole68_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole69_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole70_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole71_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole72_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole73_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole74_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole75_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole76_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole77_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole78_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole79_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole80_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole81_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole82_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole83_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole84_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole85_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole86_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole87_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole88_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole89_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole90_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole91_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
