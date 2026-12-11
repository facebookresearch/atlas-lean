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
# Presentation for hub size 8, part 3

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the presentation script for hub size 8, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Goal of hole 92 of the hub size 8 presentation. -/
def goal92 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 92 of the hub size 8 presentation. -/
def hole92 : Script :=
  (.split .hat 7 5 false false (.hubcap (.one 2 4 (.one 3 4 (.one 6 3 (.one 7 3 (.two 0 1 3 (.two 4
    5 3 .nil))))))) (.split .hat 0 5 true false .reducible (.split .spoke 1 6 false true (.split
    .spoke 4 6 true false (.hubcap (.one 2 4 (.one 3 4 (.one 5 0 (.one 6 4 (.one 7 4 (.two 0 1 2
    (.two 0 4 3 (.two 1 4 3 .nil))))))))) (.split .spoke 5 6 false false (.hubcap (.one 2 4 (.one 3
    4 (.one 6 4 (.one 7 4 (.two 0 1 2 (.two 4 5 2 .nil))))))) (.hubcap (.one 2 4 (.one 3 4 (.one 4
    0 (.one 6 4 (.one 7 4 (.two 0 1 2 (.two 0 5 3 (.two 1 5 3 .nil))))))))))) (.split .spoke 4 7
    false false (.hubcap (.one 0 0 (.one 2 4 (.one 3 4 (.one 4 0 (.one 6 4 (.one 7 4 (.two 1 5 4
    .nil)))))))) (.split .spoke 4 6 true false (.hubcap (.one 0 0 (.one 2 4 (.one 3 4 (.one 5 0
    (.one 6 4 (.one 7 4 (.two 1 4 4 .nil)))))))) (.split .spoke 5 6 false false (.similar 0 4
    false) (.split .hat 4 6 true false .reducible (.split .hat 5 5 true false .reducible (.hubcap
    (.one 0 0 (.one 2 4 (.one 3 4 (.one 4 0 (.one 6 4 (.one 7 4 (.two 1 5 4 .nil))))))))))))))))

theorem hole92_ok :
    checkScript theRedpart theDruleFork [] c2holes goal92.1 goal92.2.1 goal92.2.2 hole92 =
      true := by
  decide +kernel

/-- Goal of hole 93 of the hub size 8 presentation. -/
def goal93 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 93 of the hub size 8 presentation. -/
def hole93 : Script :=
  (.split .spoke 5 6 false false (.similar 0 2 true) (.split .spoke 1 6 true false .reducible
    (.split .spoke 4 6 true false .reducible (.split .hat 7 5 true false (.similar 0 4 false)
    (.hubcap (.one 0 2 (.one 1 0 (.one 2 4 (.one 3 4 (.one 4 0 (.one 5 2 (.one 6 4 (.one 7 4
    .nil)))))))))))))

theorem hole93_ok :
    checkScript theRedpart theDruleFork [] c2holes goal93.1 goal93.2.1 goal93.2.2 hole93 =
      true := by
  decide +kernel

/-- Goal of hole 94 of the hub size 8 presentation. -/
def goal94 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr55 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 94 of the hub size 8 presentation. -/
def hole94 : Script :=
  (.similar 0 4 false)

theorem hole94_ok :
    checkScript theRedpart theDruleFork [] c2holes goal94.1 goal94.2.1 goal94.2.2 hole94 =
      true := by
  decide +kernel

/-- Goal of hole 95 of the hub size 8 presentation. -/
def goal95 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 95 of the hub size 8 presentation. -/
def hole95 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 2 4 (.one 7 3 (.two 3 6 7 (.two 4 5 4 .nil)))))))

theorem hole95_ok :
    checkScript theRedpart theDruleFork [] c2holes goal95.1 goal95.2.1 goal95.2.2 hole95 =
      true := by
  decide +kernel

/-- Goal of hole 96 of the hub size 8 presentation. -/
def goal96 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 96 of the hub size 8 presentation. -/
def hole96 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 3 (.one 7 4 (.two 3 6 7 (.two 4 5 4 .nil)))))))

theorem hole96_ok :
    checkScript theRedpart theDruleFork [] c2holes goal96.1 goal96.2.1 goal96.2.2 hole96 =
      true := by
  decide +kernel

/-- Goal of hole 97 of the hub size 8 presentation. -/
def goal97 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 97 of the hub size 8 presentation. -/
def hole97 : Script :=
  (.hubcap (.one 3 3 (.one 4 0 (.one 5 2 (.one 6 4 (.two 0 1 4 (.two 2 7 7 .nil)))))))

theorem hole97_ok :
    checkScript theRedpart theDruleFork [] c2holes goal97.1 goal97.2.1 goal97.2.2 hole97 =
      true := by
  decide +kernel

/-- Goal of hole 98 of the hub size 8 presentation. -/
def goal98 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 98 of the hub size 8 presentation. -/
def hole98 : Script :=
  (.hubcap (.one 3 4 (.one 4 2 (.one 5 0 (.one 6 3 (.two 0 1 4 (.two 2 7 7 .nil)))))))

theorem hole98_ok :
    checkScript theRedpart theDruleFork [] c2holes goal98.1 goal98.2.1 goal98.2.2 hole98 =
      true := by
  decide +kernel

/-- Goal of hole 99 of the hub size 8 presentation. -/
def goal99 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 99 of the hub size 8 presentation. -/
def hole99 : Script :=
  (.hubcap (.one 2 3 (.one 4 2 (.one 6 3 (.one 7 3 (.two 0 1 4 (.two 3 5 5 .nil)))))))

theorem hole99_ok :
    checkScript theRedpart theDruleFork [] c2holes goal99.1 goal99.2.1 goal99.2.2 hole99 =
      true := by
  decide +kernel

/-- Goal of hole 100 of the hub size 8 presentation. -/
def goal100 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr66 .pr69 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 100 of the hub size 8 presentation. -/
def hole100 : Script :=
  (.hubcap (.one 2 3 (.one 3 3 (.one 6 3 (.one 7 3 (.two 0 1 4 (.two 4 5 4 .nil)))))))

theorem hole100_ok :
    checkScript theRedpart theDruleFork [] c2holes goal100.1 goal100.2.1 goal100.2.2 hole100 =
      true := by
  decide +kernel

/-- Goal of hole 101 of the hub size 8 presentation. -/
def goal101 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr77 .pr69 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 101 of the hub size 8 presentation. -/
def hole101 : Script :=
  (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 3 (.one 3 3 (.one 6 3 (.one 7
    3 (.two 4 5 2 .nil)))))))) (.split .hat 5 5 false false (.hubcap (.one 2 3 (.one 3 3 (.one 4 0
    (.one 5 2 (.one 6 4 (.one 7 3 (.two 0 1 4 .nil)))))))) (.hubcap (.one 2 3 (.one 3 3 (.one 6 3
    (.one 7 3 (.two 0 1 4 (.two 4 5 4 .nil)))))))))

theorem hole101_ok :
    checkScript theRedpart theDruleFork [] c2holes goal101.1 goal101.2.1 goal101.2.2 hole101 =
      true := by
  decide +kernel

/-- Goal of hole 102 of the hub size 8 presentation. -/
def goal102 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 102 of the hub size 8 presentation. -/
def hole102 : Script :=
  (.split .hat 5 5 true false (.similar 0 4 false) (.split .hat 2 5 true true (.split .hat 3 6 true
    false .reducible (.split .spoke 0 6 true false (.hubcap (.one 0 2 (.one 1 1 (.one 2 3 (.one 7 3
    (.two 3 5 6 (.two 4 6 5 .nil))))))) (.split .spoke 1 6 true false (.hubcap (.one 0 0 (.one 1 2
    (.one 2 4 (.one 7 3 (.two 3 5 6 (.two 4 6 5 .nil))))))) (.split .spoke 4 6 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 3 (.one 3 3 (.one 5 2 (.one 7 3 (.two 4 6 5 .nil)))))))) (.split
    .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 3 (.one 3 4 (.one 4 2 (.one 5 1
    (.one 6 3 (.one 7 3 .nil))))))))) (.hubcap (.one 0 2 (.one 1 2 (.one 2 3 (.one 3 3 (.one 6 3
    (.one 7 3 (.two 4 5 4 .nil))))))))))))) (.split .hat 4 5 true false (.similar 0 2 true) (.split
    .hat 6 5 true false (.similar 0 4 false) (.split .hat 0 5 true false (.similar 0 6 true)
    (.hubcap (.one 2 3 (.one 3 3 (.one 6 3 (.one 7 3 (.two 0 1 4 (.two 4 5 4 .nil))))))))))))

theorem hole102_ok :
    checkScript theRedpart theDruleFork [] c2holes goal102.1 goal102.2.1 goal102.2.2 hole102 =
      true := by
  decide +kernel

/-- Goal of hole 103 of the hub size 8 presentation. -/
def goal103 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 103 of the hub size 8 presentation. -/
def hole103 : Script :=
  .reducible

theorem hole103_ok :
    checkScript theRedpart theDruleFork [] c2holes goal103.1 goal103.2.1 goal103.2.2 hole103 =
      true := by
  decide +kernel

/-- Goal of hole 104 of the hub size 8 presentation. -/
def goal104 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 104 of the hub size 8 presentation. -/
def hole104 : Script :=
  (.hubcap (.one 2 5 (.one 6 4 (.two 0 1 3 (.two 3 4 3 (.two 5 7 5 .nil))))))

theorem hole104_ok :
    checkScript theRedpart theDruleFork [] c2holes goal104.1 goal104.2.1 goal104.2.2 hole104 =
      true := by
  decide +kernel

/-- Goal of hole 105 of the hub size 8 presentation. -/
def goal105 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 105 of the hub size 8 presentation. -/
def hole105 : Script :=
  (.split .spoke 4 7 false false (.hubcap (.one 0 1 (.one 1 3 (.one 2 4 (.one 3 2 (.one 4 0 (.one 5
    2 (.one 6 4 (.one 7 4 .nil))))))))) (.split .spoke 4 6 true false (.hubcap (.one 2 4 (.two 0 1
    3 (.two 4 7 5 (.two 3 5 5 (.two 3 6 6 (.two 5 6 6 .nil))))))) (.split .spoke 5 7 false false
    (.hubcap (.one 0 1 (.one 1 3 (.one 2 4 (.one 3 2 (.one 4 2 (.one 5 0 (.one 6 4 (.one 7 4
    .nil))))))))) (.split .hat 2 5 false false (.hubcap (.one 0 1 (.one 1 2 (.one 2 3 (.one 3 2
    (.one 4 2 (.one 7 4 (.two 5 6 6 .nil)))))))) (.hubcap (.one 0 (-1) (.one 1 3 (.one 2 4 (.one 3
    2 (.one 4 2 (.one 7 4 (.two 5 6 6 .nil))))))))))))

theorem hole105_ok :
    checkScript theRedpart theDruleFork [] c2holes goal105.1 goal105.2.1 goal105.2.2 hole105 =
      true := by
  decide +kernel

/-- Goal of hole 106 of the hub size 8 presentation. -/
def goal106 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr55 .pr55 (.cons .pr69 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr59 .pr55 (.cons .pr55 .pr55 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 106 of the hub size 8 presentation. -/
def hole106 : Script :=
  .reducible

theorem hole106_ok :
    checkScript theRedpart theDruleFork [] c2holes goal106.1 goal106.2.1 goal106.2.2 hole106 =
      true := by
  decide +kernel

/-- Goal of hole 107 of the hub size 8 presentation. -/
def goal107 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr55 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 107 of the hub size 8 presentation. -/
def hole107 : Script :=
  (.split .spoke 0 7 false false (.hubcap (.one 0 0 (.one 1 2 (.one 2 4 (.one 7 4 (.two 3 6 7 (.two
    4 5 3 .nil))))))) (.split .hat 1 5 true false .reducible (.split .hat 0 5 true false .reducible
    (.split .spoke 4 7 false false (.hubcap (.one 0 1 (.one 1 2 (.one 2 4 (.one 3 3 (.one 4 0 (.one
    5 2 (.one 6 4 (.one 7 4 .nil))))))))) (.split .spoke 4 6 true false (.hubcap (.one 0 1 (.one 1
    2 (.one 2 4 (.one 5 0 (.two 3 6 7 (.two 4 7 6 .nil))))))) (.split .spoke 5 7 false false
    (.hubcap (.one 0 1 (.one 1 2 (.one 2 4 (.one 3 3 (.one 4 2 (.one 5 0 (.one 6 4 (.one 7 4
    .nil))))))))) (.split .hat 1 6 false false (.hubcap (.one 0 0 (.one 1 2 (.one 2 4 (.one 3 3
    (.one 6 4 (.one 7 4 (.two 4 5 3 .nil)))))))) (.split .hat 4 5 false false (.hubcap (.one 0 1
    (.one 1 2 (.one 2 3 (.one 3 3 (.one 4 1 (.one 7 4 (.two 5 6 6 .nil)))))))) (.hubcap (.one 0 1
    (.one 1 2 (.one 2 4 (.one 3 3 (.one 6 4 (.one 7 4 (.two 4 5 2 .nil))))))))))))))))

theorem hole107_ok :
    checkScript theRedpart theDruleFork [] c2holes goal107.1 goal107.2.1 goal107.2.2 hole107 =
      true := by
  decide +kernel

/-- Goal of hole 108 of the hub size 8 presentation. -/
def goal108 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 108 of the hub size 8 presentation. -/
def hole108 : Script :=
  (.split .fan1 2 6 true false .reducible (.split .spoke 4 7 false false (.hubcap (.one 0 (-1)
    (.one 1 3 (.one 2 5 (.one 3 3 (.one 4 0 (.one 5 2 (.one 6 4 (.one 7 4 .nil))))))))) (.split
    .spoke 4 6 true false (.hubcap (.one 0 (-1) (.one 1 3 (.one 2 5 (.one 5 0 (.two 3 6 7 (.two 4 7
    6 .nil))))))) (.split .spoke 5 7 false false (.hubcap (.one 0 (-1) (.one 1 3 (.one 2 5 (.one 3
    3 (.one 4 2 (.one 5 0 (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 4 6 false false (.hubcap
    (.one 0 (-1) (.one 1 3 (.one 2 5 (.one 3 3 (.one 4 0 (.one 7 4 (.two 5 6 6 .nil)))))))) (.split
    .hat 4 5 true false (.hubcap (.one 0 (-1) (.one 1 3 (.one 2 5 (.one 3 3 (.one 6 4 (.one 7 4
    (.two 4 5 2 .nil)))))))) (.split .spoke 0 7 true false (.hubcap (.one 0 (-1) (.one 1 3 (.one 2
    4 (.one 3 3 (.one 4 1 (.one 7 4 (.two 5 6 6 .nil)))))))) (.split .hat 1 5 false false (.hubcap
    (.one 0 (-1) (.one 1 3 (.one 2 4 (.one 3 3 (.one 4 1 (.one 7 4 (.two 5 6 6 .nil)))))))) (.split
    .hat 5 5 false false (.hubcap (.one 0 (-1) (.one 1 3 (.one 2 5 (.one 3 3 (.one 4 1 (.one 7 4
    (.two 5 6 5 .nil)))))))) (.split .fan1 5 5 true false .reducible (.split .hat 6 5 false false
    (.hubcap (.one 0 (-1) (.one 1 3 (.one 2 5 (.one 3 3 (.one 6 4 (.one 7 4 (.two 4 5 2
    .nil)))))))) (.hubcap (.one 0 (-1) (.one 1 3 (.one 2 5 (.one 3 3 (.one 4 1 (.one 5 3 (.one 6 3
    (.one 7 3 .nil))))))))))))))))))))

theorem hole108_ok :
    checkScript theRedpart theDruleFork [] c2holes goal108.1 goal108.2.1 goal108.2.2 hole108 =
      true := by
  decide +kernel

/-- Goal of hole 109 of the hub size 8 presentation. -/
def goal109 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr55 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 109 of the hub size 8 presentation. -/
def hole109 : Script :=
  .reducible

theorem hole109_ok :
    checkScript theRedpart theDruleFork [] c2holes goal109.1 goal109.2.1 goal109.2.2 hole109 =
      true := by
  decide +kernel

/-- Goal of hole 110 of the hub size 8 presentation. -/
def goal110 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr55
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr69 .pr55 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 110 of the hub size 8 presentation. -/
def hole110 : Script :=
  .reducible

theorem hole110_ok :
    checkScript theRedpart theDruleFork [] c2holes goal110.1 goal110.2.1 goal110.2.2 hole110 =
      true := by
  decide +kernel

/-- Goal of hole 111 of the hub size 8 presentation. -/
def goal111 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr89 .pr69 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 111 of the hub size 8 presentation. -/
def hole111 : Script :=
  (.hubcap (.one 0 1 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 6 (.two 4 5 3 .nil)))))))

theorem hole111_ok :
    checkScript theRedpart theDruleFork [] c2holes goal111.1 goal111.2.1 goal111.2.2 hole111 =
      true := by
  decide +kernel

/-- Goal of hole 112 of the hub size 8 presentation. -/
def goal112 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr66 .pr69 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 112 of the hub size 8 presentation. -/
def hole112 : Script :=
  (.hubcap (.one 0 5 (.one 3 2 (.one 6 4 (.one 7 4 (.two 1 2 3 (.two 4 5 2 .nil)))))))

theorem hole112_ok :
    checkScript theRedpart theDruleFork [] c2holes goal112.1 goal112.2.1 goal112.2.2 hole112 =
      true := by
  decide +kernel

/-- Goal of hole 113 of the hub size 8 presentation. -/
def goal113 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 113 of the hub size 8 presentation. -/
def hole113 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 3 (.one 6 4 (.one 7 4 (.two 4 5 3 .nil))))))))

theorem hole113_ok :
    checkScript theRedpart theDruleFork [] c2holes goal113.1 goal113.2.1 goal113.2.2 hole113 =
      true := by
  decide +kernel

/-- Goal of hole 114 of the hub size 8 presentation. -/
def goal114 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr55
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 114 of the hub size 8 presentation. -/
def hole114 : Script :=
  (.hubcap (.one 1 2 (.one 3 2 (.one 6 4 (.one 7 4 (.two 0 2 6 (.two 4 5 2 .nil)))))))

theorem hole114_ok :
    checkScript theRedpart theDruleFork [] c2holes goal114.1 goal114.2.1 goal114.2.2 hole114 =
      true := by
  decide +kernel

/-- Goal of hole 115 of the hub size 8 presentation. -/
def goal115 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr69
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 115 of the hub size 8 presentation. -/
def hole115 : Script :=
  (.split .spoke 2 7 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 3 (.one 6 4 (.one 7
    4 (.two 4 5 3 .nil)))))))) (.split .spoke 4 7 false false (.hubcap (.one 1 2 (.one 2 4 (.one 3
    2 (.one 4 0 (.one 6 4 (.one 7 4 (.two 0 5 4 .nil)))))))) (.split .spoke 4 6 true false (.hubcap
    (.one 0 2 (.one 1 2 (.one 4 2 (.one 5 0 (.one 6 4 (.one 7 4 (.two 2 3 6 .nil)))))))) (.split
    .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 4 (.one 3 2 (.one 6 4 (.one 7 4
    (.two 4 5 2 .nil)))))))) (.hubcap (.one 1 2 (.one 2 4 (.one 3 2 (.one 4 0 (.one 6 4 (.one 7 4
    (.two 0 5 4 .nil))))))))))))

theorem hole115_ok :
    checkScript theRedpart theDruleFork [] c2holes goal115.1 goal115.2.1 goal115.2.2 hole115 =
      true := by
  decide +kernel

/-- Goal of hole 116 of the hub size 8 presentation. -/
def goal116 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr99 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr99 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 116 of the hub size 8 presentation. -/
def hole116 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 2 4 (.one 7 3 (.two 3 6 6 (.two 4 5 5 .nil)))))))

theorem hole116_ok :
    checkScript theRedpart theDruleFork [] c2holes goal116.1 goal116.2.1 goal116.2.2 hole116 =
      true := by
  decide +kernel

/-- Goal of hole 117 of the hub size 8 presentation. -/
def goal117 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr68 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 117 of the hub size 8 presentation. -/
def hole117 : Script :=
  (.hubcapCut (.one 1 3 (.one 3 2 (.one 4 0 (.one 5 2 (.two 0 2 6 (.two 6 7 7 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, (.node (.hole 18) (.node (.hole 19) (.node (.hole 20) (.node (.hole 21)
    (.node (.hole 22) (.node (.hole 23) (.node (.hole 24) (.node (.hole 25) (.node (.hole 26)
    (.hole 27)))))))))), .leaf])

theorem hole117_ok :
    checkScript theRedpart theDruleFork [] c2holes goal117.1 goal117.2.1 goal117.2.2 hole117 =
      true := by
  decide +kernel

/-- Goal of hole 118 of the hub size 8 presentation. -/
def goal118 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr68 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 118 of the hub size 8 presentation. -/
def hole118 : Script :=
  (.hubcapCut (.one 5 0 (.one 6 3 (.two 0 2 6 (.two 1 3 5 (.two 4 7 6 .nil))))) [.leaf, .leaf,
    (.node (.hole 28) (.node (.hole 29) (.node (.hole 30) (.node (.hole 31) (.node (.hole 32)
    (.node (.hole 33) (.node (.hole 34) (.node (.hole 35) (.node (.hole 36) (.hole 37)))))))))),
    .leaf, .leaf])

theorem hole118_ok :
    checkScript theRedpart theDruleFork [] c2holes goal118.1 goal118.2.1 goal118.2.2 hole118 =
      true := by
  decide +kernel

/-- Goal of hole 119 of the hub size 8 presentation. -/
def goal119 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 119 of the hub size 8 presentation. -/
def hole119 : Script :=
  (.split .spoke 2 7 true false (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 2 (.one 4 2 (.one 5
    2 (.one 6 3 (.one 7 4 .nil))))))))) (.split .spoke 4 6 true false (.hubcap (.one 0 5 (.one 1 3
    (.one 2 0 (.one 3 2 (.one 4 2 (.one 5 1 (.one 6 3 (.one 7 4 .nil))))))))) (.split .spoke 5 6
    false false (.hubcap (.one 0 5 (.one 3 2 (.one 6 3 (.one 7 4 (.two 1 2 3 (.two 4 5 3
    .nil))))))) (.hubcap (.one 0 5 (.one 1 3 (.one 3 2 (.one 6 3 (.two 2 4 2 (.two 5 7 5
    .nil))))))))))

theorem hole119_ok :
    checkScript theRedpart theDruleFork [] c2holes goal119.1 goal119.2.1 goal119.2.2 hole119 =
      true := by
  decide +kernel

/-- Goal of hole 120 of the hub size 8 presentation. -/
def goal120 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 120 of the hub size 8 presentation. -/
def hole120 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 7 3 (.two 3 6 6 (.two 4 5 5 .nil)))))))

theorem hole120_ok :
    checkScript theRedpart theDruleFork [] c2holes goal120.1 goal120.2.1 goal120.2.2 hole120 =
      true := by
  decide +kernel

/-- Goal of hole 121 of the hub size 8 presentation. -/
def goal121 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 121 of the hub size 8 presentation. -/
def hole121 : Script :=
  (.hubcap (.one 1 2 (.one 3 2 (.one 4 1 (.one 5 2 (.one 6 4 (.one 7 3 (.two 0 2 6 .nil))))))))

theorem hole121_ok :
    checkScript theRedpart theDruleFork [] c2holes goal121.1 goal121.2.1 goal121.2.2 hole121 =
      true := by
  decide +kernel

/-- Goal of hole 122 of the hub size 8 presentation. -/
def goal122 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr79
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr66 .pr79 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 122 of the hub size 8 presentation. -/
def hole122 : Script :=
  (.hubcap (.one 1 2 (.one 3 2 (.one 5 2 (.one 7 3 (.two 0 2 6 (.two 4 6 5 .nil)))))))

theorem hole122_ok :
    checkScript theRedpart theDruleFork [] c2holes goal122.1 goal122.2.1 goal122.2.2 hole122 =
      true := by
  decide +kernel

/-- Goal of hole 123 of the hub size 8 presentation. -/
def goal123 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr66 .pr56 (.cons .pr55 .pr79
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 123 of the hub size 8 presentation. -/
def hole123 : Script :=
  (.hubcap (.one 1 2 (.one 3 2 (.one 6 3 (.one 7 3 (.two 0 2 6 (.two 4 5 4 .nil)))))))

theorem hole123_ok :
    checkScript theRedpart theDruleFork [] c2holes goal123.1 goal123.2.1 goal123.2.2 hole123 =
      true := by
  decide +kernel

/-- Goal of hole 124 of the hub size 8 presentation. -/
def goal124 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr66 .pr56 (.cons .pr55 .pr56
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 124 of the hub size 8 presentation. -/
def hole124 : Script :=
  (.split .fan1 5 5 true false .reducible (.split .spoke 2 7 false false (.hubcap (.one 1 2 (.one 3
    2 (.one 7 3 (.two 2 4 4 (.two 0 5 6 (.two 0 6 7 (.two 5 6 6 .nil)))))))) (.split .hat 2 5 true
    false (.hubcap (.one 0 3 (.one 1 2 (.one 2 4 (.one 3 2 (.one 4 0 (.one 5 2 (.one 6 4 (.one 7 3
    .nil))))))))) (.split .spoke 0 7 false false (.hubcap (.one 0 1 (.one 1 2 (.one 2 3 (.one 3 2
    (.one 4 3 (.one 7 3 (.two 5 6 6 .nil)))))))) (.split .hat 1 5 true false (.hubcap (.one 0 4
    (.one 1 2 (.one 2 1 (.one 3 2 (.one 4 2 (.one 7 3 (.two 5 6 6 .nil)))))))) (.split .spoke 4 6
    false false (.hubcap (.one 1 2 (.one 2 3 (.one 3 2 (.one 4 2 (.one 6 4 (.one 7 3 (.two 0 5 4
    .nil)))))))) (.split .hat 5 5 true false .reducible (.split .hat 6 5 true false .reducible
    (.split .hat 2 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 2 (.one 6 3 (.one 7
    3 (.two 4 5 5 .nil)))))))) (.split .hat 3 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1
    (.one 3 2 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 3 .nil))))))))) (.split .fan2 2 5 true false
    .reducible (.split .hat 4 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 3 (.one 3 2 (.one
    6 3 (.one 7 3 (.two 4 5 4 .nil)))))))) (.hubcap (.one 1 2 (.one 2 3 (.one 3 2 (.one 4 3 (.one 6
    3 (.one 7 3 (.two 0 5 4 .nil))))))))))))))))))))

theorem hole124_ok :
    checkScript theRedpart theDruleFork [] c2holes goal124.1 goal124.2.1 goal124.2.2 hole124 =
      true := by
  decide +kernel

/-- Goal of hole 125 of the hub size 8 presentation. -/
def goal125 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 125 of the hub size 8 presentation. -/
def hole125 : Script :=
  (.hubcap (.one 1 2 (.one 3 2 (.one 6 3 (.one 7 3 (.two 0 2 6 (.two 4 5 4 .nil)))))))

theorem hole125_ok :
    checkScript theRedpart theDruleFork [] c2holes goal125.1 goal125.2.1 goal125.2.2 hole125 =
      true := by
  decide +kernel

/-- The goals of the holes of part 3. -/
def part3Holes : List ScriptGoal :=
  [goal92, goal93, goal94, goal95, goal96, goal97, goal98, goal99, goal100, goal101, goal102,
    goal103, goal104, goal105, goal106, goal107, goal108, goal109, goal110, goal111, goal112,
    goal113, goal114, goal115, goal116, goal117, goal118, goal119, goal120, goal121, goal122,
    goal123, goal124, goal125]

theorem part3Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part3Holes, g.Holds := by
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
