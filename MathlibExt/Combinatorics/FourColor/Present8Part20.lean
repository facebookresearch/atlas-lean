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
# Presentation for hub size 8, part 20

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the presentation script for hub size 8, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Goal of hole 777 of the hub size 8 presentation. -/
def goal777 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr66
    (.cons6 .pr56 .pr69 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 777 of the hub size 8 presentation. -/
def hole777 : Script :=
  (.split .hat 4 5 false false (.hubcap (.two 0 1 5 (.two 2 7 6 (.two 3 4 4 (.two 5 6 5 .nil)))))
    (.split .hat 6 5 true false .reducible (.split .hat 2 5 false false (.hubcap (.one 1 2 (.one 2
    2 (.two 0 6 6 (.two 3 4 5 (.two 5 7 5 .nil)))))) (.split .hat 5 5 false false (.hubcap (.one 2
    3 (.one 3 3 (.one 4 2 (.one 7 3 (.two 0 1 5 (.two 5 6 4 .nil))))))) (.split .fan1 4 6 true
    false .reducible (.split .hat 3 5 false false (.hubcap (.one 4 3 (.one 7 3 (.two 0 1 5 (.two 2
    3 4 (.two 5 6 5 .nil)))))) (.hubcap (.one 3 2 (.one 7 3 (.two 0 6 7 (.two 1 2 4 (.two 4 5 4
    .nil))))))))))))

theorem hole777_ok :
    checkScript theRedpart theDruleFork [] c2holes goal777.1 goal777.2.1 goal777.2.2 hole777 =
      true := by
  decide +kernel

/-- Goal of hole 778 of the hub size 8 presentation. -/
def goal778 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 778 of the hub size 8 presentation. -/
def hole778 : Script :=
  (.similar 0 1 false)

theorem hole778_ok :
    checkScript theRedpart theDruleFork [] c2holes goal778.1 goal778.2.1 goal778.2.2 hole778 =
      true := by
  decide +kernel

/-- Goal of hole 779 of the hub size 8 presentation. -/
def goal779 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 779 of the hub size 8 presentation. -/
def hole779 : Script :=
  (.similar 0 2 false)

theorem hole779_ok :
    checkScript theRedpart theDruleFork [] c2holes goal779.1 goal779.2.1 goal779.2.2 hole779 =
      true := by
  decide +kernel

/-- Goal of hole 780 of the hub size 8 presentation. -/
def goal780 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 780 of the hub size 8 presentation. -/
def hole780 : Script :=
  (.similar 0 3 false)

theorem hole780_ok :
    checkScript theRedpart theDruleFork [] c2holes goal780.1 goal780.2.1 goal780.2.2 hole780 =
      true := by
  decide +kernel

/-- Goal of hole 781 of the hub size 8 presentation. -/
def goal781 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 781 of the hub size 8 presentation. -/
def hole781 : Script :=
  (.similar 0 4 false)

theorem hole781_ok :
    checkScript theRedpart theDruleFork [] c2holes goal781.1 goal781.2.1 goal781.2.2 hole781 =
      true := by
  decide +kernel

/-- Goal of hole 782 of the hub size 8 presentation. -/
def goal782 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 782 of the hub size 8 presentation. -/
def hole782 : Script :=
  (.similar 0 5 false)

theorem hole782_ok :
    checkScript theRedpart theDruleFork [] c2holes goal782.1 goal782.2.1 goal782.2.2 hole782 =
      true := by
  decide +kernel

/-- Goal of hole 783 of the hub size 8 presentation. -/
def goal783 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 783 of the hub size 8 presentation. -/
def hole783 : Script :=
  (.similar 0 6 false)

theorem hole783_ok :
    checkScript theRedpart theDruleFork [] c2holes goal783.1 goal783.2.1 goal783.2.2 hole783 =
      true := by
  decide +kernel

/-- Goal of hole 784 of the hub size 8 presentation. -/
def goal784 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 784 of the hub size 8 presentation. -/
def hole784 : Script :=
  (.similar 0 7 false)

theorem hole784_ok :
    checkScript theRedpart theDruleFork [] c2holes goal784.1 goal784.2.1 goal784.2.2 hole784 =
      true := by
  decide +kernel

/-- Goal of hole 785 of the hub size 8 presentation. -/
def goal785 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 785 of the hub size 8 presentation. -/
def hole785 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 2 4 (.one 3 4 (.two 4 5 6 (.two 6 7 4 .nil)))))))

theorem hole785_ok :
    checkScript theRedpart theDruleFork [] c2holes goal785.1 goal785.2.1 goal785.2.2 hole785 =
      true := by
  decide +kernel

/-- Goal of hole 786 of the hub size 8 presentation. -/
def goal786 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr89 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 786 of the hub size 8 presentation. -/
def hole786 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 4 (.two 4 5 6 (.two 6 7 6 .nil)))))))

theorem hole786_ok :
    checkScript theRedpart theDruleFork [] c2holes goal786.1 goal786.2.1 goal786.2.2 hole786 =
      true := by
  decide +kernel

/-- Goal of hole 787 of the hub size 8 presentation. -/
def goal787 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 787 of the hub size 8 presentation. -/
def hole787 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 2 (.two 4 5 6 (.two 6 7 6 .nil)))))))

theorem hole787_ok :
    checkScript theRedpart theDruleFork [] c2holes goal787.1 goal787.2.1 goal787.2.2 hole787 =
      true := by
  decide +kernel

/-- Goal of hole 788 of the hub size 8 presentation. -/
def goal788 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 788 of the hub size 8 presentation. -/
def hole788 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 2 (.one 3 0 (.two 4 5 4 (.two 6 7 6 .nil)))))))

theorem hole788_ok :
    checkScript theRedpart theDruleFork [] c2holes goal788.1 goal788.2.1 goal788.2.2 hole788 =
      true := by
  decide +kernel

/-- Goal of hole 789 of the hub size 8 presentation. -/
def goal789 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 789 of the hub size 8 presentation. -/
def hole789 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 4 0 (.one 5 2 (.two 2 3 4 (.two 6 7 6 .nil)))))))

theorem hole789_ok :
    checkScript theRedpart theDruleFork [] c2holes goal789.1 goal789.2.1 goal789.2.2 hole789 =
      true := by
  decide +kernel

/-- Goal of hole 790 of the hub size 8 presentation. -/
def goal790 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 790 of the hub size 8 presentation. -/
def hole790 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 5 0 (.two 3 4 4 (.two 6 7 4 .nil)))))))

theorem hole790_ok :
    checkScript theRedpart theDruleFork [] c2holes goal790.1 goal790.2.1 goal790.2.2 hole790 =
      true := by
  decide +kernel

/-- Goal of hole 791 of the hub size 8 presentation. -/
def goal791 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59
    (.cons .pr69 .pr59 .nil)))))))))

/-- Hole 791 of the hub size 8 presentation. -/
def hole791 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 6 0 (.one 7 2 (.two 2 3 6 (.two 4 5 4 .nil)))))))

theorem hole791_ok :
    checkScript theRedpart theDruleFork [] c2holes goal791.1 goal791.2.1 goal791.2.2 hole791 =
      true := by
  decide +kernel

/-- Goal of hole 792 of the hub size 8 presentation. -/
def goal792 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr89 .pr59 .nil)))))))))

/-- Hole 792 of the hub size 8 presentation. -/
def hole792 : Script :=
  (.hubcap (.one 0 2 (.one 1 4 (.one 2 4 (.one 7 0 (.two 3 4 6 (.two 5 6 4 .nil)))))))

theorem hole792_ok :
    checkScript theRedpart theDruleFork [] c2holes goal792.1 goal792.2.1 goal792.2.2 hole792 =
      true := by
  decide +kernel

/-- Goal of hole 793 of the hub size 8 presentation. -/
def goal793 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr79
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil)))))))))

/-- Hole 793 of the hub size 8 presentation. -/
def hole793 : Script :=
  (.hubcap (.two 0 7 4 (.two 1 2 4 (.two 3 4 6 (.two 5 6 6 .nil)))))

theorem hole793_ok :
    checkScript theRedpart theDruleFork [] c2holes goal793.1 goal793.2.1 goal793.2.2 hole793 =
      true := by
  decide +kernel

/-- Goal of hole 794 of the hub size 8 presentation. -/
def goal794 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil)))))))))

/-- Hole 794 of the hub size 8 presentation. -/
def hole794 : Script :=
  (.hubcap (.two 0 1 4 (.two 2 3 4 (.two 4 5 6 (.two 6 7 6 .nil)))))

theorem hole794_ok :
    checkScript theRedpart theDruleFork [] c2holes goal794.1 goal794.2.1 goal794.2.2 hole794 =
      true := by
  decide +kernel

/-- Goal of hole 795 of the hub size 8 presentation. -/
def goal795 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil)))))))))

/-- Hole 795 of the hub size 8 presentation. -/
def hole795 : Script :=
  (.hubcap (.two 0 7 6 (.two 1 2 4 (.two 3 4 4 (.two 5 6 6 .nil)))))

theorem hole795_ok :
    checkScript theRedpart theDruleFork [] c2holes goal795.1 goal795.2.1 goal795.2.2 hole795 =
      true := by
  decide +kernel

/-- Goal of hole 796 of the hub size 8 presentation. -/
def goal796 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil)))))))))

/-- Hole 796 of the hub size 8 presentation. -/
def hole796 : Script :=
  (.hubcap (.two 0 1 6 (.two 2 3 4 (.two 4 5 4 (.two 6 7 6 .nil)))))

theorem hole796_ok :
    checkScript theRedpart theDruleFork [] c2holes goal796.1 goal796.2.1 goal796.2.2 hole796 =
      true := by
  decide +kernel

/-- Goal of hole 797 of the hub size 8 presentation. -/
def goal797 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil)))))))))

/-- Hole 797 of the hub size 8 presentation. -/
def hole797 : Script :=
  (.hubcap (.two 0 7 6 (.two 1 2 6 (.two 3 4 4 (.two 5 6 4 .nil)))))

theorem hole797_ok :
    checkScript theRedpart theDruleFork [] c2holes goal797.1 goal797.2.1 goal797.2.2 hole797 =
      true := by
  decide +kernel

/-- Goal of hole 798 of the hub size 8 presentation. -/
def goal798 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr79
    (.cons .pr67 .pr59 .nil)))))))))

/-- Hole 798 of the hub size 8 presentation. -/
def hole798 : Script :=
  (.hubcap (.two 0 1 6 (.two 2 3 6 (.two 4 5 4 (.two 6 7 4 .nil)))))

theorem hole798_ok :
    checkScript theRedpart theDruleFork [] c2holes goal798.1 goal798.2.1 goal798.2.2 hole798 =
      true := by
  decide +kernel

/-- Goal of hole 799 of the hub size 8 presentation. -/
def goal799 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr67 .pr79 .nil)))))))))

/-- Hole 799 of the hub size 8 presentation. -/
def hole799 : Script :=
  (.hubcap (.two 0 7 4 (.two 1 2 6 (.two 3 4 6 (.two 5 6 4 .nil)))))

theorem hole799_ok :
    checkScript theRedpart theDruleFork [] c2holes goal799.1 goal799.2.1 goal799.2.2 hole799 =
      true := by
  decide +kernel

/-- Goal of hole 800 of the hub size 8 presentation. -/
def goal800 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr67 .pr79 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 .nil)))))))))

/-- Hole 800 of the hub size 8 presentation. -/
def hole800 : Script :=
  (.hubcap (.two 0 1 4 (.two 2 3 6 (.two 4 5 6 (.two 6 7 4 .nil)))))

theorem hole800_ok :
    checkScript theRedpart theDruleFork [] c2holes goal800.1 goal800.2.1 goal800.2.2 hole800 =
      true := by
  decide +kernel

/-- Goal of hole 801 of the hub size 8 presentation. -/
def goal801 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr77 .pr56 (.cons .pr77 .pr56
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 .nil)))))))))

/-- Hole 801 of the hub size 8 presentation. -/
def hole801 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 4 (.two 4 5 6 (.two 6 7 4 .nil)))))))

theorem hole801_ok :
    checkScript theRedpart theDruleFork [] c2holes goal801.1 goal801.2.1 goal801.2.2 hole801 =
      true := by
  decide +kernel

/-- Goal of hole 802 of the hub size 8 presentation. -/
def goal802 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr77 .pr56 (.cons .pr66 .pr56
    (.cons .pr77 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 .nil)))))))))

/-- Hole 802 of the hub size 8 presentation. -/
def hole802 : Script :=
  (.hubcap (.one 0 4 (.one 1 0 (.one 2 4 (.one 3 2 (.two 4 5 6 (.two 6 7 4 .nil)))))))

theorem hole802_ok :
    checkScript theRedpart theDruleFork [] c2holes goal802.1 goal802.2.1 goal802.2.2 hole802 =
      true := by
  decide +kernel

/-- Goal of hole 803 of the hub size 8 presentation. -/
def goal803 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr77 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr77 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 .nil)))))))))

/-- Hole 803 of the hub size 8 presentation. -/
def hole803 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 2 (.one 3 4 (.two 4 5 4 (.two 6 7 4 .nil)))))))

theorem hole803_ok :
    checkScript theRedpart theDruleFork [] c2holes goal803.1 goal803.2.1 goal803.2.2 hole803 =
      true := by
  decide +kernel

/-- Goal of hole 804 of the hub size 8 presentation. -/
def goal804 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr77 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr77 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 .nil)))))))))

/-- Hole 804 of the hub size 8 presentation. -/
def hole804 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 4 4 (.one 5 2 (.two 2 3 4 (.two 6 7 4 .nil)))))))

theorem hole804_ok :
    checkScript theRedpart theDruleFork [] c2holes goal804.1 goal804.2.1 goal804.2.2 hole804 =
      true := by
  decide +kernel

/-- Goal of hole 805 of the hub size 8 presentation. -/
def goal805 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr77 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr77 .pr56 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 .nil)))))))))

/-- Hole 805 of the hub size 8 presentation. -/
def hole805 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 3 (.one 5 4 (.two 3 4 4 (.two 6 7 3 .nil)))))))

theorem hole805_ok :
    checkScript theRedpart theDruleFork [] c2holes goal805.1 goal805.2.1 goal805.2.2 hole805 =
      true := by
  decide +kernel

/-- Goal of hole 806 of the hub size 8 presentation. -/
def goal806 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr77 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr77 .pr56
    (.cons .pr67 .pr56 .nil)))))))))

/-- Hole 806 of the hub size 8 presentation. -/
def hole806 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 3 (.one 3 3 (.one 6 4 (.one 7 0 (.two 4 5 4 .nil))))))))

theorem hole806_ok :
    checkScript theRedpart theDruleFork [] c2holes goal806.1 goal806.2.1 goal806.2.2 hole806 =
      true := by
  decide +kernel

/-- Goal of hole 807 of the hub size 8 presentation. -/
def goal807 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr77 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr67 .pr56 .nil)))))))))

/-- Hole 807 of the hub size 8 presentation. -/
def hole807 : Script :=
  (.split .spoke 7 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 3 (.one 3 3 (.one 4 3 (.one 5
    3 (.one 6 2 (.one 7 2 .nil))))))))) (.split .hat 2 5 false false (.hubcap (.one 0 4 (.one 3 3
    (.one 4 3 (.one 5 3 (.two 1 2 3 (.two 6 7 4 .nil))))))) (.split .hat 3 5 true false (.hubcap
    (.one 0 4 (.one 1 1 (.one 2 3 (.one 5 3 (.two 3 4 5 (.two 6 7 4 .nil))))))) (.split .hat 1 5
    true false (.hubcap (.one 0 4 (.one 1 2 (.one 4 3 (.one 5 3 (.two 2 3 4 (.two 6 7 4 .nil)))))))
    (.split .hat 4 5 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 2 (.one 5
    3 (.one 6 3 (.one 7 2 .nil))))))))) (.split .hat 5 5 false false (.hubcap (.one 0 4 (.one 1 2
    (.two 2 3 5 (.two 4 5 5 (.two 6 7 4 .nil)))))) (.hubcap (.one 0 4 (.one 1 2 (.one 4 3 (.one 5 3
    (.two 2 3 4 (.two 6 7 4 .nil)))))))))))))

theorem hole807_ok :
    checkScript theRedpart theDruleFork [] c2holes goal807.1 goal807.2.1 goal807.2.2 hole807 =
      true := by
  decide +kernel

/-- Goal of hole 808 of the hub size 8 presentation. -/
def goal808 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))), (.cons .pr66 .pr56 (.cons .pr77 .pr56 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    .nil)))))))))

/-- Hole 808 of the hub size 8 presentation. -/
def hole808 : Script :=
  (.similar 0 1 false)

theorem hole808_ok :
    checkScript theRedpart theDruleFork [] c2holes goal808.1 goal808.2.1 goal808.2.2 hole808 =
      true := by
  decide +kernel

/-- Goal of hole 809 of the hub size 8 presentation. -/
def goal809 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))), (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr77 .pr56
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    .nil)))))))))

/-- Hole 809 of the hub size 8 presentation. -/
def hole809 : Script :=
  (.similar 0 2 false)

theorem hole809_ok :
    checkScript theRedpart theDruleFork [] c2holes goal809.1 goal809.2.1 goal809.2.2 hole809 =
      true := by
  decide +kernel

/-- Goal of hole 810 of the hub size 8 presentation. -/
def goal810 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))), (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr77 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    .nil)))))))))

/-- Hole 810 of the hub size 8 presentation. -/
def hole810 : Script :=
  (.similar 0 3 false)

theorem hole810_ok :
    checkScript theRedpart theDruleFork [] c2holes goal810.1 goal810.2.1 goal810.2.2 hole810 =
      true := by
  decide +kernel

/-- Goal of hole 811 of the hub size 8 presentation. -/
def goal811 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))), (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr77 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    .nil)))))))))

/-- Hole 811 of the hub size 8 presentation. -/
def hole811 : Script :=
  (.similar 0 4 false)

theorem hole811_ok :
    checkScript theRedpart theDruleFork [] c2holes goal811.1 goal811.2.1 goal811.2.2 hole811 =
      true := by
  decide +kernel

/-- Goal of hole 812 of the hub size 8 presentation. -/
def goal812 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))), (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr77 .pr56 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    .nil)))))))))

/-- Hole 812 of the hub size 8 presentation. -/
def hole812 : Script :=
  (.similar 0 5 false)

theorem hole812_ok :
    checkScript theRedpart theDruleFork [] c2holes goal812.1 goal812.2.1 goal812.2.2 hole812 =
      true := by
  decide +kernel

/-- Goal of hole 813 of the hub size 8 presentation. -/
def goal813 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 .nil)))))))), (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr77 .pr56 (.cons .pr67 .pr56
    .nil)))))))))

/-- Hole 813 of the hub size 8 presentation. -/
def hole813 : Script :=
  (.similar 0 6 false)

theorem hole813_ok :
    checkScript theRedpart theDruleFork [] c2holes goal813.1 goal813.2.1 goal813.2.2 hole813 =
      true := by
  decide +kernel

/-- Goal of hole 814 of the hub size 8 presentation. -/
def goal814 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil)))))))), (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr77 .pr56
    .nil)))))))))

/-- Hole 814 of the hub size 8 presentation. -/
def hole814 : Script :=
  (.similar 0 7 false)

theorem hole814_ok :
    checkScript theRedpart theDruleFork [] c2holes goal814.1 goal814.2.1 goal814.2.2 hole814 =
      true := by
  decide +kernel

/-- Goal of hole 815 of the hub size 8 presentation. -/
def goal815 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons6 .pr56 .pr55 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 .nil)))))))), (.cons6 .pr56 .pr55 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    .nil)))))))))

/-- Hole 815 of the hub size 8 presentation. -/
def hole815 : Script :=
  (.hubcap (.one 0 1 (.one 1 3 (.one 2 3 (.one 7 3 (.two 3 4 5 (.two 5 6 5 .nil)))))))

theorem hole815_ok :
    checkScript theRedpart theDruleFork [] c2holes goal815.1 goal815.2.1 goal815.2.2 hole815 =
      true := by
  decide +kernel

/-- Goal of hole 816 of the hub size 8 presentation. -/
def goal816 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons6 .pr56 .pr69 (.cons6 .pr56 .pr55
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 .nil)))))))), (.cons6 .pr56 .pr69 (.cons6 .pr56 .pr55 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    .nil)))))))))

/-- Hole 816 of the hub size 8 presentation. -/
def hole816 : Script :=
  (.hubcap (.one 0 3 (.one 1 1 (.one 2 3 (.one 3 3 (.two 4 5 5 (.two 6 7 5 .nil)))))))

theorem hole816_ok :
    checkScript theRedpart theDruleFork [] c2holes goal816.1 goal816.2.1 goal816.2.2 hole816 =
      true := by
  decide +kernel

/-- Goal of hole 817 of the hub size 8 presentation. -/
def goal817 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons6 .pr56 .pr69 (.cons6 .pr56 .pr69
    (.cons6 .pr56 .pr55 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 .nil)))))))), (.cons6 .pr56 .pr69 (.cons6 .pr56 .pr69 (.cons6 .pr56 .pr55
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    .nil)))))))))

/-- Hole 817 of the hub size 8 presentation. -/
def hole817 : Script :=
  (.hubcap (.one 0 3 (.one 1 3 (.one 2 1 (.one 3 3 (.two 4 5 5 (.two 6 7 5 .nil)))))))

theorem hole817_ok :
    checkScript theRedpart theDruleFork [] c2holes goal817.1 goal817.2.1 goal817.2.2 hole817 =
      true := by
  decide +kernel

/-- Goal of hole 818 of the hub size 8 presentation. -/
def goal818 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))), (.cons6 .pr56 .pr69 (.cons6 .pr56 .pr69 (.cons6 .pr56 .pr69
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    .nil)))))))))

/-- Hole 818 of the hub size 8 presentation. -/
def hole818 : Script :=
  (.split .hat 1 5 false false (.hubcap (.one 2 3 (.one 5 3 (.two 0 1 4 (.two 3 4 5 (.two 6 7 5
    .nil)))))) (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 5 3 (.two 1 2 4 (.two 3 4 5
    (.two 6 7 5 .nil)))))) (.split .fan1 1 6 true false .reducible (.split .hat 3 5 false false
    (.hubcap (.one 0 3 (.one 1 2 (.one 4 3 (.one 5 3 (.two 2 3 4 (.two 6 7 5 .nil))))))) (.split
    .fan1 2 6 true false .reducible (.split .hat 4 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one
    2 3 (.one 5 3 (.two 3 4 4 (.two 6 7 5 .nil))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one
    3 3 (.two 4 5 5 (.two 6 7 5 .nil)))))))))))))

theorem hole818_ok :
    checkScript theRedpart theDruleFork [] c2holes goal818.1 goal818.2.1 goal818.2.2 hole818 =
      true := by
  decide +kernel

/-- The goals of the holes of part 20. -/
def part20Holes : List ScriptGoal :=
  [goal777, goal778, goal779, goal780, goal781, goal782, goal783, goal784, goal785, goal786,
    goal787, goal788, goal789, goal790, goal791, goal792, goal793, goal794, goal795, goal796,
    goal797, goal798, goal799, goal800, goal801, goal802, goal803, goal804, goal805, goal806,
    goal807, goal808, goal809, goal810, goal811, goal812, goal813, goal814, goal815, goal816,
    goal817, goal818]

theorem part20Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part20Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole777_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole778_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole779_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole780_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole781_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole782_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole783_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole784_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole785_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole786_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole787_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole788_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole789_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole790_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole791_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole792_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole793_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole794_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole795_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole796_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole797_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole798_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole799_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole800_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole801_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole802_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole803_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole804_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole805_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole806_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole807_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole808_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole809_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole810_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole811_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole812_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole813_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole814_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole815_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole816_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole817_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole818_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
