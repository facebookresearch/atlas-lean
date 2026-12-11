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
# Presentation for hub size 7, part 21

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 733 of the hub size 7 presentation. -/
def goal733 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr66 .pr55 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 733 of the hub size 7 presentation. -/
def hole733 : Script :=
  (.split .hat 1 6 false false (.hubcap (.one 1 0 (.one 2 2 (.two 0 4 4 (.two 3 5 4 (.two 3 6 2
    (.two 5 6 3 .nil))))))) (.split .hat 5 6 false false (.hubcap (.one 1 0 (.one 2 2 (.one 3 2
    (.one 4 1 (.one 6 1 (.two 0 5 4 .nil))))))) (.split .hat 5 5 true false (.hubcap (.one 1 0
    (.one 2 2 (.one 3 1 (.two 0 5 4 (.two 4 6 3 .nil)))))) (.hubcap (.one 1 0 (.two 0 6 4 (.two 2 3
    3 (.two 4 5 3 .nil))))))))

theorem hole733_ok :
    checkScript theRedpart theDruleFork [] c2holes goal733.1 goal733.2.1 goal733.2.2 hole733 =
      true := by
  decide +kernel

/-- Goal of hole 734 of the hub size 7 presentation. -/
def goal734 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr59 (.cons6 .pr59 .pr69 (.cons .pr66 .pr55 (.cons .pr77 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 734 of the hub size 7 presentation. -/
def hole734 : Script :=
  (.similar 0 6 true)

theorem hole734_ok :
    checkScript theRedpart theDruleFork [] c2holes goal734.1 goal734.2.1 goal734.2.2 hole734 =
      true := by
  decide +kernel

/-- Goal of hole 735 of the hub size 7 presentation. -/
def goal735 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr69 (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr59 (.cons6 .pr59 .pr69 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 735 of the hub size 7 presentation. -/
def hole735 : Script :=
  (.hubcap (.one 0 0 (.one 1 1 (.one 2 3 (.two 3 6 3 (.two 4 5 3 .nil))))))

theorem hole735_ok :
    checkScript theRedpart theDruleFork [] c2holes goal735.1 goal735.2.1 goal735.2.2 hole735 =
      true := by
  decide +kernel

/-- Goal of hole 736 of the hub size 7 presentation. -/
def goal736 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr69 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr79 (.cons6 .pr59 .pr69 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 736 of the hub size 7 presentation. -/
def hole736 : Script :=
  (.hubcap (.one 1 0 (.one 2 1 (.two 4 5 3 (.two 0 3 6 (.two 0 6 4 (.two 3 6 3 .nil)))))))

theorem hole736_ok :
    checkScript theRedpart theDruleFork [] c2holes goal736.1 goal736.2.1 goal736.2.2 hole736 =
      true := by
  decide +kernel

/-- Goal of hole 737 of the hub size 7 presentation. -/
def goal737 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr69 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr56 (.cons6 .pr59 .pr69 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 737 of the hub size 7 presentation. -/
def hole737 : Script :=
  (.split .fan1 2 5 true false .reducible (.split .hat 3 6 false false (.hubcap (.one 1 1 (.two 0 2
    4 (.two 3 6 2 (.two 4 5 3 .nil))))) (.split .hat 6 5 true false (.hubcap (.one 0 2 (.one 1 1
    (.one 6 1 (.two 2 3 3 (.two 4 5 3 .nil)))))) (.split .hat 1 6 false false (.hubcap (.one 1 1
    (.one 2 2 (.one 6 0 (.two 0 3 4 (.two 4 5 3 .nil)))))) (.split .hat 2 5 true false (.hubcap
    (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 2 (.one 6 0 (.two 4 5 3 .nil))))))) (.split .hat 3 5
    false false (.hubcap (.one 1 0 (.one 3 2 (.one 6 0 (.two 0 2 5 (.two 4 5 3 .nil)))))) (.split
    .fan1 3 6 true false .reducible (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 3 3 (.one
    6 0 (.two 1 2 2 (.two 4 5 3 .nil)))))) (.hubcap (.one 0 2 (.one 6 0 (.two 1 2 3 (.two 3 4 4
    (.two 3 5 4 (.two 4 5 3 .nil)))))))))))))))

theorem hole737_ok :
    checkScript theRedpart theDruleFork [] c2holes goal737.1 goal737.2.1 goal737.2.2 hole737 =
      true := by
  decide +kernel

/-- Goal of hole 738 of the hub size 7 presentation. -/
def goal738 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons6 .pr59 .pr69 (.cons .pr66 .pr55 (.cons .pr66 .pr55 (.cons .pr66 .pr59 .nil))))))))

/-- Part of a presentation script. -/
def hole738_0 : Script :=
  (.split .fan2 0 5 true false .reducible (.hubcap (.one 0 2 (.one 3 2 (.one 4 2 (.two 1 2 2 (.two
    5 6 2 .nil)))))))

/-- Hole 738 of the hub size 7 presentation. -/
def hole738 : Script :=
  (.split .hat 3 5 false false (.similar 0 6 true) (.split .hat 2 5 true false .reducible (.split
    .hat 6 5 true false .reducible (.split .fan1 2 5 true false .reducible (.split .fan1 3 6 true
    false .reducible (.split .fan1 4 6 true false .reducible (.split .fan1 5 5 true false
    .reducible (.split .spoke 0 7 false false (.hubcap (.one 0 0 (.one 3 2 (.one 4 2 (.two 1 2 3
    (.two 5 6 3 .nil)))))) (.split .hat 1 6 false false (.hubcap (.one 0 1 (.one 3 2 (.one 4 2
    (.two 1 2 2 (.two 5 6 3 .nil)))))) (.split .hat 2 6 false false (.hubcap (.one 0 2 (.one 1 0
    (.one 2 1 (.one 3 2 (.one 4 2 (.two 5 6 3 .nil))))))) (.split .hat 6 6 false false (.hubcap
    (.one 0 2 (.one 3 2 (.one 4 2 (.one 5 1 (.one 6 0 (.two 1 2 3 .nil))))))) (.split .hat 0 6
    false false (.hubcap (.one 0 1 (.one 3 2 (.one 4 2 (.two 1 2 3 (.two 5 6 2 .nil)))))) (.split
    .hat 1 5 false true (.split .hat 0 5 false false (.hubcap (.one 0 2 (.one 3 2 (.one 4 2 (.two 1
    2 2 (.two 5 6 2 .nil)))))) (.split .fan1 0 5 true false .reducible (.split .fan1 5 6 false
    false (.hubcap (.one 3 2 (.one 4 2 (.one 6 0 (.two 0 5 4 (.two 1 2 2 .nil)))))) (.hubcap (.one
    0 2 (.one 3 2 (.one 4 2 (.one 5 1 (.one 6 1 (.two 1 2 2 .nil)))))))))) (.split .hat 0 5 false
    false (.similar 0 6 true) (.split .fan1 0 5 true false .reducible (.split .fan1 1 5 true false
    .reducible (.split .fan1 6 5 true false .reducible hole738_0)))))))))))))))))

theorem hole738_ok :
    checkScript theRedpart theDruleFork [] c2holes goal738.1 goal738.2.1 goal738.2.2 hole738 =
      true := by
  decide +kernel

/-- Goal of hole 739 of the hub size 7 presentation. -/
def goal739 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr69 (.cons .pr79 .pr59 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 739 of the hub size 7 presentation. -/
def hole739 : Script :=
  (.similar 1 2 false)

theorem hole739_ok :
    checkScript theRedpart theDruleFork [] c2holes goal739.1 goal739.2.1 goal739.2.2 hole739 =
      true := by
  decide +kernel

/-- Goal of hole 740 of the hub size 7 presentation. -/
def goal740 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 740 of the hub size 7 presentation. -/
def hole740 : Script :=
  (.similar 1 6 false)

theorem hole740_ok :
    checkScript theRedpart theDruleFork [] c2holes goal740.1 goal740.2.1 goal740.2.2 hole740 =
      true := by
  decide +kernel

/-- Goal of hole 741 of the hub size 7 presentation. -/
def goal741 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr55 .nil))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr55 .nil))))))))

/-- Hole 741 of the hub size 7 presentation. -/
def hole741 : Script :=
  (.similar 0 2 false)

theorem hole741_ok :
    checkScript theRedpart theDruleFork [] c2holes goal741.1 goal741.2.1 goal741.2.2 hole741 =
      true := by
  decide +kernel

/-- Goal of hole 742 of the hub size 7 presentation. -/
def goal742 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr89 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 742 of the hub size 7 presentation. -/
def hole742 : Script :=
  (.hubcap (.one 0 0 (.one 1 0 (.one 2 4 (.two 3 4 3 (.two 5 6 3 .nil))))))

theorem hole742_ok :
    checkScript theRedpart theDruleFork [] c2holes goal742.1 goal742.2.1 goal742.2.2 hole742 =
      true := by
  decide +kernel

/-- Goal of hole 743 of the hub size 7 presentation. -/
def goal743 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr79
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 743 of the hub size 7 presentation. -/
def hole743 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.two 3 4 3 (.two 5 6 3 .nil))))))

theorem hole743_ok :
    checkScript theRedpart theDruleFork [] c2holes goal743.1 goal743.2.1 goal743.2.2 hole743 =
      true := by
  decide +kernel

/-- Goal of hole 744 of the hub size 7 presentation. -/
def goal744 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 744 of the hub size 7 presentation. -/
def hole744 : Script :=
  (.hubcap (.one 0 4 (.one 1 0 (.one 2 0 (.two 3 4 3 (.two 5 6 3 .nil))))))

theorem hole744_ok :
    checkScript theRedpart theDruleFork [] c2holes goal744.1 goal744.2.1 goal744.2.2 hole744 =
      true := by
  decide +kernel

/-- Goal of hole 745 of the hub size 7 presentation. -/
def goal745 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr79 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 745 of the hub size 7 presentation. -/
def hole745 : Script :=
  (.hubcap (.one 1 0 (.one 3 1 (.one 6 1 (.two 0 5 4 (.two 2 4 4 .nil))))))

theorem hole745_ok :
    checkScript theRedpart theDruleFork [] c2holes goal745.1 goal745.2.1 goal745.2.2 hole745 =
      true := by
  decide +kernel

/-- Goal of hole 746 of the hub size 7 presentation. -/
def goal746 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr55 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 746 of the hub size 7 presentation. -/
def hole746 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.two 3 4 3 (.two 5 6 3 .nil))))))

theorem hole746_ok :
    checkScript theRedpart theDruleFork [] c2holes goal746.1 goal746.2.1 goal746.2.2 hole746 =
      true := by
  decide +kernel

/-- Goal of hole 747 of the hub size 7 presentation. -/
def goal747 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr66 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 747 of the hub size 7 presentation. -/
def hole747 : Script :=
  (.split .hat 1 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 4 (.two 3 4 2 (.two 5 6 2
    .nil)))))) (.split .hat 2 6 false false (.hubcap (.one 0 4 (.one 1 0 (.one 2 2 (.two 3 4 2
    (.two 5 6 2 .nil)))))) (.split .hat 3 5 false false (.hubcap (.one 1 0 (.two 0 2 6 (.two 3 4 2
    (.two 5 6 2 .nil))))) (.split .hat 2 5 true false (.hubcap (.one 0 4 (.one 1 0 (.one 2 3 (.two
    3 4 1 (.two 5 6 2 .nil)))))) (.split .hat 6 6 false false (.hubcap (.one 0 4 (.one 1 0 (.one 6
    0 (.two 2 3 4 (.two 4 5 2 .nil)))))) (.split .hat 0 5 false false (.hubcap (.one 1 0 (.two 0 2
    6 (.two 3 4 2 (.two 5 6 2 .nil))))) (.split .hat 1 5 true false (.hubcap (.one 0 3 (.one 1 0
    (.one 2 4 (.two 3 4 2 (.two 5 6 1 .nil)))))) (.split .hat 4 6 false false (.hubcap (.one 1 0
    (.one 2 4 (.one 3 0 (.two 0 4 4 (.two 5 6 2 .nil)))))) (.split .fan1 0 5 false false (.hubcap
    (.one 0 2 (.one 1 0 (.one 2 4 (.two 3 4 2 (.two 5 6 2 .nil)))))) (.hubcap (.one 0 4 (.one 1 0
    (.one 6 0 (.two 2 4 4 (.two 3 5 2 .nil)))))))))))))))

theorem hole747_ok :
    checkScript theRedpart theDruleFork [] c2holes goal747.1 goal747.2.1 goal747.2.2 hole747 =
      true := by
  decide +kernel

/-- Goal of hole 748 of the hub size 7 presentation. -/
def goal748 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr69 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr79 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 748 of the hub size 7 presentation. -/
def hole748 : Script :=
  (.similar 0 5 false)

theorem hole748_ok :
    checkScript theRedpart theDruleFork [] c2holes goal748.1 goal748.2.1 goal748.2.2 hole748 =
      true := by
  decide +kernel

/-- Goal of hole 749 of the hub size 7 presentation. -/
def goal749 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr69 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 749 of the hub size 7 presentation. -/
def hole749 : Script :=
  (.similar 1 6 false)

theorem hole749_ok :
    checkScript theRedpart theDruleFork [] c2holes goal749.1 goal749.2.1 goal749.2.2 hole749 =
      true := by
  decide +kernel

/-- Goal of hole 750 of the hub size 7 presentation. -/
def goal750 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr69 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons
    .pr66 .pr55 .nil))))))))

/-- Hole 750 of the hub size 7 presentation. -/
def hole750 : Script :=
  .reducible

theorem hole750_ok :
    checkScript theRedpart theDruleFork [] c2holes goal750.1 goal750.2.1 goal750.2.2 hole750 =
      true := by
  decide +kernel

/-- Goal of hole 751 of the hub size 7 presentation. -/
def goal751 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons
    .pr69 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons
    .pr66 .pr69 .nil))))))))

/-- Hole 751 of the hub size 7 presentation. -/
def hole751 : Script :=
  (.hubcap (.one 0 0 (.two 1 2 4 (.two 3 4 3 (.two 5 6 3 .nil)))))

theorem hole751_ok :
    checkScript theRedpart theDruleFork [] c2holes goal751.1 goal751.2.1 goal751.2.2 hole751 =
      true := by
  decide +kernel

/-- Goal of hole 752 of the hub size 7 presentation. -/
def goal752 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons
    .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons
    .pr66 .pr69 .nil))))))))

/-- Hole 752 of the hub size 7 presentation. -/
def hole752 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.two 3 4 3 (.two 5 6 3 .nil))))))

theorem hole752_ok :
    checkScript theRedpart theDruleFork [] c2holes goal752.1 goal752.2.1 goal752.2.2 hole752 =
      true := by
  decide +kernel

/-- Goal of hole 753 of the hub size 7 presentation. -/
def goal753 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons
    .pr67 .pr59 (.cons .pr66 .pr79 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons
    .pr66 .pr69 .nil))))))))

/-- Hole 753 of the hub size 7 presentation. -/
def hole753 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.two 3 4 3 (.two 5 6 3 .nil))))))

theorem hole753_ok :
    checkScript theRedpart theDruleFork [] c2holes goal753.1 goal753.2.1 goal753.2.2 hole753 =
      true := by
  decide +kernel

/-- Goal of hole 754 of the hub size 7 presentation. -/
def goal754 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 .nil))))))), (.cons .pr77 .pr59 (.cons
    .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons
    .pr66 .pr79 .nil))))))))

/-- Hole 754 of the hub size 7 presentation. -/
def hole754 : Script :=
  (.hubcap (.one 0 2 (.one 5 1 (.one 6 0 (.two 1 2 4 (.two 3 4 3 .nil))))))

theorem hole754_ok :
    checkScript theRedpart theDruleFork [] c2holes goal754.1 goal754.2.1 goal754.2.2 hole754 =
      true := by
  decide +kernel

/-- Goal of hole 755 of the hub size 7 presentation. -/
def goal755 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons
    .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons
    .pr66 .pr66 .nil))))))))

/-- Hole 755 of the hub size 7 presentation. -/
def hole755 : Script :=
  (.split .hat 0 6 false false (.hubcap (.one 0 1 (.two 1 2 4 (.two 3 4 3 (.two 5 6 2 .nil)))))
    (.split .hat 5 5 false false (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.two 1 4 3
    (.two 2 3 3 (.two 5 6 2 .nil))))) (.split .hat 1 6 false false (.hubcap (.one 0 1 (.two 1 2 4
    (.two 3 4 3 (.two 5 6 2 .nil))))) (.split .hat 1 5 true false (.hubcap (.one 0 2 (.two 1 2 4
    (.two 3 4 3 (.two 5 6 1 .nil))))) (.split .hat 2 5 false false (.hubcap (.one 0 2 (.two 1 2 3
    (.two 3 4 3 (.two 5 6 2 .nil))))) (.hubcap (.one 0 2 (.one 1 1 (.one 2 3 (.two 3 4 2 (.two 5 6
    2 .nil)))))))))) (.split .spoke 1 6 false false (.similar 1 1 false) (.split .hat 2 5 true
    false .reducible (.split .fan1 2 5 true false .reducible (.split .fan1 3 5 true false
    .reducible (.split .fan1 4 5 true false .reducible (.split .fan1 5 5 true false .reducible
    (.split .hat 1 5 false false (.hubcap (.one 0 2 (.two 1 2 2 (.two 3 4 3 (.two 5 6 3 .nil)))))
    (.hubcap (.one 0 2 (.two 1 2 3 (.two 3 4 3 (.two 5 6 2 .nil))))))))))))))

theorem hole755_ok :
    checkScript theRedpart theDruleFork [] c2holes goal755.1 goal755.2.1 goal755.2.2 hole755 =
      true := by
  decide +kernel

/-- Goal of hole 756 of the hub size 7 presentation. -/
def goal756 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr55 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 756 of the hub size 7 presentation. -/
def hole756 : Script :=
  (.similar 0 6 true)

theorem hole756_ok :
    checkScript theRedpart theDruleFork [] c2holes goal756.1 goal756.2.1 goal756.2.2 hole756 =
      true := by
  decide +kernel

/-- Goal of hole 757 of the hub size 7 presentation. -/
def goal757 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 757 of the hub size 7 presentation. -/
def hole757 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 4 2 (.two 2 3 3 (.two 5 6 3 .nil))))))

theorem hole757_ok :
    checkScript theRedpart theDruleFork [] c2holes goal757.1 goal757.2.1 goal757.2.2 hole757 =
      true := by
  decide +kernel

/-- Goal of hole 758 of the hub size 7 presentation. -/
def goal758 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 758 of the hub size 7 presentation. -/
def hole758 : Script :=
  (.hubcap (.one 1 2 (.two 0 4 3 (.two 2 3 2 (.two 5 6 3 .nil)))))

theorem hole758_ok :
    checkScript theRedpart theDruleFork [] c2holes goal758.1 goal758.2.1 goal758.2.2 hole758 =
      true := by
  decide +kernel

/-- Goal of hole 759 of the hub size 7 presentation. -/
def goal759 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 759 of the hub size 7 presentation. -/
def hole759 : Script :=
  (.hubcap (.one 6 2 (.two 0 3 3 (.two 1 2 3 (.two 4 5 2 .nil)))))

theorem hole759_ok :
    checkScript theRedpart theDruleFork [] c2holes goal759.1 goal759.2.1 goal759.2.2 hole759 =
      true := by
  decide +kernel

/-- Goal of hole 760 of the hub size 7 presentation. -/
def goal760 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr79 (.cons
    .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 760 of the hub size 7 presentation. -/
def hole760 : Script :=
  (.hubcap (.one 1 0 (.two 0 6 5 (.two 2 3 2 (.two 4 5 3 .nil)))))

theorem hole760_ok :
    checkScript theRedpart theDruleFork [] c2holes goal760.1 goal760.2.1 goal760.2.2 hole760 =
      true := by
  decide +kernel

/-- Goal of hole 761 of the hub size 7 presentation. -/
def goal761 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons
    .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr79 .nil))))))))

/-- Hole 761 of the hub size 7 presentation. -/
def hole761 : Script :=
  (.hubcap (.one 6 0 (.two 0 1 5 (.two 2 3 3 (.two 4 5 2 .nil)))))

theorem hole761_ok :
    checkScript theRedpart theDruleFork [] c2holes goal761.1 goal761.2.1 goal761.2.2 hole761 =
      true := by
  decide +kernel

/-- Goal of hole 762 of the hub size 7 presentation. -/
def goal762 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr66 (.cons
    .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr56 .nil))))))))

/-- Hole 762 of the hub size 7 presentation. -/
def hole762 : Script :=
  (.split .hat 1 5 false false (.hubcap (.one 1 1 (.two 0 6 4 (.two 2 3 2 (.two 4 5 3 .nil)))))
    (.hubcap (.one 6 1 (.two 0 5 5 (.two 1 2 2 (.two 3 4 2 .nil))))))

theorem hole762_ok :
    checkScript theRedpart theDruleFork [] c2holes goal762.1 goal762.2.1 goal762.2.2 hole762 =
      true := by
  decide +kernel

/-- Goal of hole 763 of the hub size 7 presentation. -/
def goal763 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr69
    (.cons .pr66 .pr66 .nil))))))))

/-- Hole 763 of the hub size 7 presentation. -/
def hole763 : Script :=
  (.similar 0 6 true)

theorem hole763_ok :
    checkScript theRedpart theDruleFork [] c2holes goal763.1 goal763.2.1 goal763.2.2 hole763 =
      true := by
  decide +kernel

/-- Goal of hole 764 of the hub size 7 presentation. -/
def goal764 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr55 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr69
    (.cons .pr66 .pr55 .nil))))))))

/-- Hole 764 of the hub size 7 presentation. -/
def hole764 : Script :=
  (.hubcap (.one 4 1 (.one 5 2 (.one 6 1 (.two 0 3 3 (.two 1 2 3 .nil))))))

theorem hole764_ok :
    checkScript theRedpart theDruleFork [] c2holes goal764.1 goal764.2.1 goal764.2.2 hole764 =
      true := by
  decide +kernel

/-- Goal of hole 765 of the hub size 7 presentation. -/
def goal765 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr55 (.cons .pr66 .pr79 (.cons .pr66 .pr69 (.cons .pr66 .pr69
    (.cons .pr66 .pr55 .nil))))))))

/-- Hole 765 of the hub size 7 presentation. -/
def hole765 : Script :=
  (.hubcap (.one 0 2 (.one 3 0 (.one 4 2 (.two 1 2 3 (.two 5 6 3 .nil))))))

theorem hole765_ok :
    checkScript theRedpart theDruleFork [] c2holes goal765.1 goal765.2.1 goal765.2.2 hole765 =
      true := by
  decide +kernel

/-- Goal of hole 766 of the hub size 7 presentation. -/
def goal766 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr55 (.cons .pr66 .pr66 (.cons .pr66 .pr69 (.cons .pr66 .pr79
    (.cons .pr66 .pr55 .nil))))))))

/-- Hole 766 of the hub size 7 presentation. -/
def hole766 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 4 0 (.two 2 3 3 (.two 5 6 3 .nil))))))

theorem hole766_ok :
    checkScript theRedpart theDruleFork [] c2holes goal766.1 goal766.2.1 goal766.2.2 hole766 =
      true := by
  decide +kernel

/-- Goal of hole 767 of the hub size 7 presentation. -/
def goal767 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr55 (.cons .pr66 .pr66 (.cons .pr66 .pr69 (.cons .pr66 .pr66
    (.cons .pr66 .pr55 .nil))))))))

/-- Hole 767 of the hub size 7 presentation. -/
def hole767 : Script :=
  (.split .hat 0 6 false false (.hubcap (.one 1 2 (.two 0 4 2 (.two 2 3 3 (.two 5 6 3 .nil)))))
    (.split .hat 0 5 true false (.hubcap (.one 1 1 (.one 2 2 (.one 3 1 (.two 0 4 3 (.two 5 6 3
    .nil)))))) (.split .hat 1 6 false false (.hubcap (.one 4 2 (.two 0 1 2 (.two 2 3 3 (.two 5 6 3
    .nil))))) (.split .fan1 0 5 false false (.hubcap (.one 1 2 (.two 0 4 2 (.two 2 3 3 (.two 5 6 3
    .nil))))) (.hubcap (.one 1 1 (.one 2 2 (.one 3 1 (.two 0 4 3 (.two 5 6 3 .nil))))))))))

theorem hole767_ok :
    checkScript theRedpart theDruleFork [] c2holes goal767.1 goal767.2.1 goal767.2.2 hole767 =
      true := by
  decide +kernel

/-- Goal of hole 768 of the hub size 7 presentation. -/
def goal768 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons
    .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 768 of the hub size 7 presentation. -/
def hole768 : Script :=
  (.similar 0 1 false)

theorem hole768_ok :
    checkScript theRedpart theDruleFork [] c2holes goal768.1 goal768.2.1 goal768.2.2 hole768 =
      true := by
  decide +kernel

/-- Goal of hole 769 of the hub size 7 presentation. -/
def goal769 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 769 of the hub size 7 presentation. -/
def hole769 : Script :=
  (.similar 0 2 false)

theorem hole769_ok :
    checkScript theRedpart theDruleFork [] c2holes goal769.1 goal769.2.1 goal769.2.2 hole769 =
      true := by
  decide +kernel

/-- Goal of hole 770 of the hub size 7 presentation. -/
def goal770 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 770 of the hub size 7 presentation. -/
def hole770 : Script :=
  (.similar 0 3 false)

theorem hole770_ok :
    checkScript theRedpart theDruleFork [] c2holes goal770.1 goal770.2.1 goal770.2.2 hole770 =
      true := by
  decide +kernel

/-- Goal of hole 771 of the hub size 7 presentation. -/
def goal771 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 771 of the hub size 7 presentation. -/
def hole771 : Script :=
  (.similar 0 4 false)

theorem hole771_ok :
    checkScript theRedpart theDruleFork [] c2holes goal771.1 goal771.2.1 goal771.2.2 hole771 =
      true := by
  decide +kernel

/-- Goal of hole 772 of the hub size 7 presentation. -/
def goal772 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 772 of the hub size 7 presentation. -/
def hole772 : Script :=
  (.similar 0 5 false)

theorem hole772_ok :
    checkScript theRedpart theDruleFork [] c2holes goal772.1 goal772.2.1 goal772.2.2 hole772 =
      true := by
  decide +kernel

/-- Goal of hole 773 of the hub size 7 presentation. -/
def goal773 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 773 of the hub size 7 presentation. -/
def hole773 : Script :=
  (.similar 0 6 false)

theorem hole773_ok :
    checkScript theRedpart theDruleFork [] c2holes goal773.1 goal773.2.1 goal773.2.2 hole773 =
      true := by
  decide +kernel

/-- Goal of hole 774 of the hub size 7 presentation. -/
def goal774 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons
    .pr66 .pr55 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 774 of the hub size 7 presentation. -/
def hole774 : Script :=
  .reducible

theorem hole774_ok :
    checkScript theRedpart theDruleFork [] c2holes goal774.1 goal774.2.1 goal774.2.2 hole774 =
      true := by
  decide +kernel

/-- Goal of hole 775 of the hub size 7 presentation. -/
def goal775 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons
    .pr66 .pr55 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr55 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 775 of the hub size 7 presentation. -/
def hole775 : Script :=
  .reducible

theorem hole775_ok :
    checkScript theRedpart theDruleFork [] c2holes goal775.1 goal775.2.1 goal775.2.2 hole775 =
      true := by
  decide +kernel

/-- Goal of hole 776 of the hub size 7 presentation. -/
def goal776 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons
    .pr66 .pr55 (.cons .pr66 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 776 of the hub size 7 presentation. -/
def hole776 : Script :=
  (.hubcap (.one 2 1 (.two 0 1 4 (.two 3 6 3 (.two 4 5 2 .nil)))))

theorem hole776_ok :
    checkScript theRedpart theDruleFork [] c2holes goal776.1 goal776.2.1 goal776.2.2 hole776 =
      true := by
  decide +kernel

/-- Goal of hole 777 of the hub size 7 presentation. -/
def goal777 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons
    .pr66 .pr55 (.cons .pr66 .pr55 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 777 of the hub size 7 presentation. -/
def hole777 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.two 1 3 4 (.two 4 5 1 (.two 4 6 2 (.two 5 6 2 .nil)))))))

theorem hole777_ok :
    checkScript theRedpart theDruleFork [] c2holes goal777.1 goal777.2.1 goal777.2.2 hole777 =
      true := by
  decide +kernel

/-- Goal of hole 778 of the hub size 7 presentation. -/
def goal778 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons
    .pr66 .pr55 (.cons .pr66 .pr66 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 778 of the hub size 7 presentation. -/
def hole778 : Script :=
  (.hubcap (.two 1 2 3 (.two 4 5 2 (.two 0 3 4 (.two 0 6 4 (.two 3 6 3 .nil))))))

theorem hole778_ok :
    checkScript theRedpart theDruleFork [] c2holes goal778.1 goal778.2.1 goal778.2.2 hole778 =
      true := by
  decide +kernel

/-- Goal of hole 779 of the hub size 7 presentation. -/
def goal779 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 779 of the hub size 7 presentation. -/
def hole779 : Script :=
  (.split .hat 2 5 true false (.similar 0 1 false) (.split .hat 3 5 true false (.similar 0 2 false)
    (.split .hat 4 5 true false (.similar 0 3 false) (.split .hat 5 5 true false (.similar 0 4
    false) (.split .hat 6 5 true false (.similar 0 5 false) (.split .hat 0 5 true false (.similar 0
    6 false) (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.two 3 4 2 (.two 5 6 2 .nil))))))))))))

theorem hole779_ok :
    checkScript theRedpart theDruleFork [] c2holes goal779.1 goal779.2.1 goal779.2.2 hole779 =
      true := by
  decide +kernel

/-- The goals of the holes of part 21. -/
def part21Holes : List ScriptGoal :=
  [goal733, goal734, goal735, goal736, goal737, goal738, goal739, goal740, goal741, goal742,
    goal743, goal744, goal745, goal746, goal747, goal748, goal749, goal750, goal751, goal752,
    goal753, goal754, goal755, goal756, goal757, goal758, goal759, goal760, goal761, goal762,
    goal763, goal764, goal765, goal766, goal767, goal768, goal769, goal770, goal771, goal772,
    goal773, goal774, goal775, goal776, goal777, goal778, goal779]

theorem part21Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part21Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole733_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole734_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole735_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole736_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole737_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole738_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole739_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole740_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole741_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole742_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole743_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole744_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole745_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole746_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole747_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole748_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole749_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole750_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole751_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole752_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole753_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole754_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole755_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole756_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole757_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole758_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole759_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole760_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole761_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole762_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole763_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole764_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole765_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole766_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole767_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole768_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole769_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole770_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole771_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole772_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole773_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole774_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole775_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole776_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole777_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole778_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole779_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
