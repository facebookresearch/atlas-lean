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
# Presentation for hub size 8, part 4

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the presentation script for hub size 8, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Goal of hole 126 of the hub size 8 presentation. -/
def goal126 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr69
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr69 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 126 of the hub size 8 presentation. -/
def hole126 : Script :=
  (.hubcap (.one 1 2 (.one 3 2 (.one 6 3 (.one 7 3 (.two 0 2 6 (.two 4 5 4 .nil)))))))

theorem hole126_ok :
    checkScript theRedpart theDruleFork [] c2holes goal126.1 goal126.2.1 goal126.2.2 hole126 =
      true := by
  decide +kernel

/-- Goal of hole 127 of the hub size 8 presentation. -/
def goal127 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr55 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 127 of the hub size 8 presentation. -/
def hole127 : Script :=
  (.split .spoke 2 7 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 2 (.one 6 3 (.one 7
    3 (.two 4 5 5 .nil)))))))) (.split .hat 3 5 false false (.hubcap (.one 1 2 (.one 3 2 (.one 4 1
    (.one 5 4 (.one 6 3 (.one 7 3 (.two 0 2 5 .nil)))))))) (.hubcap (.one 1 2 (.one 3 2 (.one 6 3
    (.one 7 3 (.two 0 2 6 (.two 4 5 4 .nil)))))))))

theorem hole127_ok :
    checkScript theRedpart theDruleFork [] c2holes goal127.1 goal127.2.1 goal127.2.2 hole127 =
      true := by
  decide +kernel

/-- Goal of hole 128 of the hub size 8 presentation. -/
def goal128 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 128 of the hub size 8 presentation. -/
def hole128 : Script :=
  (.split .hat 5 5 true false .reducible (.split .hat 6 5 true false .reducible (.split .fan1 4 5
    true false .reducible (.split .spoke 0 7 false false (.hubcap (.one 0 2 (.one 1 2 (.one 3 3
    (.one 4 3 (.one 6 3 (.one 7 3 (.two 2 5 4 .nil)))))))) (.split .hat 1 5 true false .reducible
    (.split .spoke 2 7 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 3 (.one 4 3 (.one
    5 1 (.one 6 3 (.one 7 3 .nil))))))))) (.hubcap (.one 1 2 (.one 3 3 (.one 6 3 (.one 7 3 (.two 0
    2 6 (.two 4 5 3 .nil)))))))))))))

theorem hole128_ok :
    checkScript theRedpart theDruleFork [] c2holes goal128.1 goal128.2.1 goal128.2.2 hole128 =
      true := by
  decide +kernel

/-- Goal of hole 129 of the hub size 8 presentation. -/
def goal129 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr55 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 129 of the hub size 8 presentation. -/
def hole129 : Script :=
  .reducible

theorem hole129_ok :
    checkScript theRedpart theDruleFork [] c2holes goal129.1 goal129.2.1 goal129.2.2 hole129 =
      true := by
  decide +kernel

/-- Goal of hole 130 of the hub size 8 presentation. -/
def goal130 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr69 .pr55 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 130 of the hub size 8 presentation. -/
def hole130 : Script :=
  .reducible

theorem hole130_ok :
    checkScript theRedpart theDruleFork [] c2holes goal130.1 goal130.2.1 goal130.2.2 hole130 =
      true := by
  decide +kernel

/-- Goal of hole 131 of the hub size 8 presentation. -/
def goal131 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr89 .pr69 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 131 of the hub size 8 presentation. -/
def hole131 : Script :=
  (.hubcap (.one 0 0 (.one 3 4 (.one 6 4 (.one 7 4 (.two 1 2 5 (.two 4 5 3 .nil)))))))

theorem hole131_ok :
    checkScript theRedpart theDruleFork [] c2holes goal131.1 goal131.2.1 goal131.2.2 hole131 =
      true := by
  decide +kernel

/-- Goal of hole 132 of the hub size 8 presentation. -/
def goal132 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr67 .pr69 (.cons .pr89 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 132 of the hub size 8 presentation. -/
def hole132 : Script :=
  (.hubcap (.one 1 0 (.one 2 3 (.one 6 4 (.one 7 4 (.two 0 3 6 (.two 4 5 3 .nil)))))))

theorem hole132_ok :
    checkScript theRedpart theDruleFork [] c2holes goal132.1 goal132.2.1 goal132.2.2 hole132 =
      true := by
  decide +kernel

/-- Goal of hole 133 of the hub size 8 presentation. -/
def goal133 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr67 .pr69 (.cons .pr67 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 133 of the hub size 8 presentation. -/
def hole133 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 3 (.one 6 4 (.one 7 4 (.two 4 5 3 .nil))))))))

theorem hole133_ok :
    checkScript theRedpart theDruleFork [] c2holes goal133.1 goal133.2.1 goal133.2.2 hole133 =
      true := by
  decide +kernel

/-- Goal of hole 134 of the hub size 8 presentation. -/
def goal134 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr67 .pr59
    (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 134 of the hub size 8 presentation. -/
def hole134 : Script :=
  (.hubcap (.one 1 0 (.one 3 3 (.one 6 4 (.one 7 4 (.two 0 2 5 (.two 4 5 3 .nil)))))))

theorem hole134_ok :
    checkScript theRedpart theDruleFork [] c2holes goal134.1 goal134.2.1 goal134.2.2 hole134 =
      true := by
  decide +kernel

/-- Goal of hole 135 of the hub size 8 presentation. -/
def goal135 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 135 of the hub size 8 presentation. -/
def hole135 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 3 3 (.one 6 4 (.one 7 4 (.two 4 5 3 (.two 0 1 3
    (.two 0 2 5 (.two 1 2 5 .nil)))))))) (.split .spoke 5 6 true false .reducible (.split .spoke 1
    6 true false (.hubcap (.one 0 0 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 (.two 1 2 5
    .nil)))))))) (.split .hat 1 6 false false (.hubcap (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 0
    (.one 6 4 (.one 7 4 (.two 0 1 2 .nil)))))))) (.split .hat 1 5 true false (.hubcap (.one 2 3
    (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 (.two 0 1 2 .nil)))))))) (.split .hat 2 5
    false false (.hubcap (.one 1 1 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 4 (.one 7 4 (.two 0 2 4
    .nil)))))))) (.hubcap (.one 0 0 (.one 1 2 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 4
    (.one 7 4 .nil)))))))))))))))

theorem hole135_ok :
    checkScript theRedpart theDruleFork [] c2holes goal135.1 goal135.2.1 goal135.2.2 hole135 =
      true := by
  decide +kernel

/-- Goal of hole 136 of the hub size 8 presentation. -/
def goal136 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr66 .pr69 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr79 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 136 of the hub size 8 presentation. -/
def hole136 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 3 (.one 6 4 (.one 7 4 (.two 4 5 3 .nil))))))))

theorem hole136_ok :
    checkScript theRedpart theDruleFork [] c2holes goal136.1 goal136.2.1 goal136.2.2 hole136 =
      true := by
  decide +kernel

/-- Goal of hole 137 of the hub size 8 presentation. -/
def goal137 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr79
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr66 .pr79 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr56 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 137 of the hub size 8 presentation. -/
def hole137 : Script :=
  (.hubcap (.one 0 1 (.one 3 4 (.one 6 4 (.one 7 4 (.two 1 2 4 (.two 4 5 3 .nil)))))))

theorem hole137_ok :
    checkScript theRedpart theDruleFork [] c2holes goal137.1 goal137.2.1 goal137.2.2 hole137 =
      true := by
  decide +kernel

/-- Goal of hole 138 of the hub size 8 presentation. -/
def goal138 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr66 .pr66 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr56 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 138 of the hub size 8 presentation. -/
def hole138 : Script :=
  (.split .fan1 0 5 true false .reducible (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 3
    3 (.one 6 4 (.one 7 4 (.two 1 2 3 (.two 4 5 3 .nil))))))) (.split .fan1 2 5 true false
    .reducible (.split .spoke 4 7 false false (.hubcap (.one 0 3 (.one 4 0 (.one 6 4 (.one 7 4
    (.two 1 2 4 (.two 3 5 5 .nil))))))) (.split .spoke 4 6 true false (.hubcap (.one 0 3 (.one 1 2
    (.one 2 2 (.one 3 3 (.one 4 2 (.one 5 0 (.one 6 4 (.one 7 4 .nil))))))))) (.split .spoke 5 6
    false false (.hubcap (.one 0 3 (.one 3 3 (.one 6 4 (.one 7 4 (.two 1 2 4 (.two 4 5 2
    .nil))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 4 0 (.one 6 4 (.one 7 4 (.two 3 5 5
    .nil))))))))))))))

theorem hole138_ok :
    checkScript theRedpart theDruleFork [] c2holes goal138.1 goal138.2.1 goal138.2.2 hole138 =
      true := by
  decide +kernel

/-- Goal of hole 139 of the hub size 8 presentation. -/
def goal139 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil)))))))), (.cons .pr66 .pr69 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 139 of the hub size 8 presentation. -/
def hole139 : Script :=
  (.split .hat 3 5 true false .reducible (.split .spoke 4 6 false false (.hubcap (.one 2 2 (.one 3
    2 (.one 6 4 (.one 7 4 (.two 0 1 5 (.two 4 5 3 .nil))))))) (.hubcap (.one 2 2 (.one 3 3 (.one 4
    2 (.one 5 0 (.one 6 4 (.one 7 4 (.two 0 1 5 .nil))))))))))

theorem hole139_ok :
    checkScript theRedpart theDruleFork [] c2holes goal139.1 goal139.2.1 goal139.2.2 hole139 =
      true := by
  decide +kernel

/-- Goal of hole 140 of the hub size 8 presentation. -/
def goal140 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 140 of the hub size 8 presentation. -/
def hole140 : Script :=
  (.hubcap (.one 0 0 (.one 7 3 (.two 1 2 5 (.two 3 5 6 (.two 4 6 6 .nil))))))

theorem hole140_ok :
    checkScript theRedpart theDruleFork [] c2holes goal140.1 goal140.2.1 goal140.2.2 hole140 =
      true := by
  decide +kernel

/-- Goal of hole 141 of the hub size 8 presentation. -/
def goal141 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr69 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 141 of the hub size 8 presentation. -/
def hole141 : Script :=
  (.hubcap (.one 2 0 (.one 7 4 (.two 0 1 5 (.two 3 6 6 (.two 4 5 5 .nil))))))

theorem hole141_ok :
    checkScript theRedpart theDruleFork [] c2holes goal141.1 goal141.2.1 goal141.2.2 hole141 =
      true := by
  decide +kernel

/-- Goal of hole 142 of the hub size 8 presentation. -/
def goal142 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr89 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 142 of the hub size 8 presentation. -/
def hole142 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 3 (.one 3 3 (.two 4 6 6 (.two 5 7 6 .nil)))))))

theorem hole142_ok :
    checkScript theRedpart theDruleFork [] c2holes goal142.1 goal142.2.1 goal142.2.2 hole142 =
      true := by
  decide +kernel

/-- Goal of hole 143 of the hub size 8 presentation. -/
def goal143 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 143 of the hub size 8 presentation. -/
def hole143 : Script :=
  (.hubcap (.one 0 4 (.one 3 3 (.one 4 0 (.one 6 3 (.two 1 2 5 (.two 5 7 5 .nil)))))))

theorem hole143_ok :
    checkScript theRedpart theDruleFork [] c2holes goal143.1 goal143.2.1 goal143.2.2 hole143 =
      true := by
  decide +kernel

/-- Goal of hole 144 of the hub size 8 presentation. -/
def goal144 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 144 of the hub size 8 presentation. -/
def hole144 : Script :=
  (.hubcap (.one 6 3 (.two 3 4 5 (.two 5 7 6 (.two 0 1 4 (.two 0 2 5 (.two 1 2 4 .nil)))))))

theorem hole144_ok :
    checkScript theRedpart theDruleFork [] c2holes goal144.1 goal144.2.1 goal144.2.2 hole144 =
      true := by
  decide +kernel

/-- Goal of hole 145 of the hub size 8 presentation. -/
def goal145 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr79
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 145 of the hub size 8 presentation. -/
def hole145 : Script :=
  (.hubcap (.one 0 2 (.one 6 3 (.two 1 2 5 (.two 3 4 5 (.two 5 7 5 .nil))))))

theorem hole145_ok :
    checkScript theRedpart theDruleFork [] c2holes goal145.1 goal145.2.1 goal145.2.2 hole145 =
      true := by
  decide +kernel

/-- Goal of hole 146 of the hub size 8 presentation. -/
def goal146 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 146 of the hub size 8 presentation. -/
def hole146 : Script :=
  (.split .hat 2 6 false false (.hubcap (.one 0 4 (.one 6 3 (.two 1 3 4 (.two 2 7 5 (.two 4 5 4
    .nil)))))) (.split .hat 3 5 false false (.hubcap (.one 3 2 (.one 6 3 (.two 0 1 5 (.two 2 7 6
    (.two 4 5 4 .nil)))))) (.split .spoke 2 6 true false (.hubcap (.one 0 2 (.one 1 2 (.one 2 4
    (.one 3 3 (.one 4 0 (.one 5 2 (.one 6 3 (.one 7 3 .nil))))))))) (.split .spoke 0 6 false false
    (.hubcap (.one 0 4 (.one 1 0 (.one 2 4 (.one 3 2 (.one 6 3 (.one 7 3 (.two 4 5 4 .nil))))))))
    (.split .hat 0 5 true false .reducible (.split .hat 1 5 false false (.hubcap (.one 0 4 (.one 3
    2 (.one 6 3 (.one 7 3 (.two 1 2 4 (.two 4 5 4 .nil))))))) (.hubcap (.one 2 3 (.one 3 2 (.one 6
    3 (.one 7 3 (.two 0 1 5 (.two 4 5 4 .nil)))))))))))))

theorem hole146_ok :
    checkScript theRedpart theDruleFork [] c2holes goal146.1 goal146.2.1 goal146.2.2 hole146 =
      true := by
  decide +kernel

/-- Goal of hole 147 of the hub size 8 presentation. -/
def goal147 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 147 of the hub size 8 presentation. -/
def hole147 : Script :=
  (.split .hat 4 5 true false .reducible (.split .hat 5 5 true false .reducible (.split .spoke 2 6
    true false (.hubcap (.one 0 4 (.one 1 2 (.one 2 2 (.one 3 2 (.one 6 3 (.one 7 3 (.two 4 5 4
    .nil)))))))) (.split .spoke 0 6 false false (.hubcap (.one 0 4 (.one 1 0 (.one 2 3 (.one 3 2
    (.one 6 3 (.one 7 3 (.two 4 5 5 .nil)))))))) (.split .hat 1 5 false false (.hubcap (.one 3 2
    (.one 6 3 (.two 0 1 4 (.two 2 4 5 (.two 5 7 6 .nil)))))) (.hubcap (.one 2 2 (.one 3 2 (.one 6 3
    (.two 0 1 5 (.two 4 5 5 (.two 4 7 6 (.two 5 7 6 .nil)))))))))))))

theorem hole147_ok :
    checkScript theRedpart theDruleFork [] c2holes goal147.1 goal147.2.1 goal147.2.2 hole147 =
      true := by
  decide +kernel

/-- Goal of hole 148 of the hub size 8 presentation. -/
def goal148 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 148 of the hub size 8 presentation. -/
def hole148 : Script :=
  .reducible

theorem hole148_ok :
    checkScript theRedpart theDruleFork [] c2holes goal148.1 goal148.2.1 goal148.2.2 hole148 =
      true := by
  decide +kernel

/-- Goal of hole 149 of the hub size 8 presentation. -/
def goal149 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr56 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr66 .nil)))))))))

/-- Hole 149 of the hub size 8 presentation. -/
def hole149 : Script :=
  .reducible

theorem hole149_ok :
    checkScript theRedpart theDruleFork [] c2holes goal149.1 goal149.2.1 goal149.2.2 hole149 =
      true := by
  decide +kernel

/-- Goal of hole 150 of the hub size 8 presentation. -/
def goal150 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr55 .pr55 (.cons .pr55 .pr79 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons6 .pr59 .pr55 (.cons .pr55 .pr55
    (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 150 of the hub size 8 presentation. -/
def hole150 : Script :=
  .reducible

theorem hole150_ok :
    checkScript theRedpart theDruleFork [] c2holes goal150.1 goal150.2.1 goal150.2.2 hole150 =
      true := by
  decide +kernel

/-- Goal of hole 151 of the hub size 8 presentation. -/
def goal151 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr79
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons .pr55 .pr55
    (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 151 of the hub size 8 presentation. -/
def hole151 : Script :=
  (.hubcap (.one 0 2 (.one 5 2 (.one 6 4 (.two 3 4 4 (.two 1 2 5 (.two 1 7 5 (.two 2 7 7
    .nil))))))))

theorem hole151_ok :
    checkScript theRedpart theDruleFork [] c2holes goal151.1 goal151.2.1 goal151.2.2 hole151 =
      true := by
  decide +kernel

/-- Goal of hole 152 of the hub size 8 presentation. -/
def goal152 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr77 .pr56
    (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons .pr55 .pr55
    (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 152 of the hub size 8 presentation. -/
def hole152 : Script :=
  (.hubcap (.one 2 2 (.one 3 2 (.one 4 2 (.one 5 2 (.one 6 4 (.one 7 4 (.two 0 1 4 .nil))))))))

theorem hole152_ok :
    checkScript theRedpart theDruleFork [] c2holes goal152.1 goal152.2.1 goal152.2.2 hole152 =
      true := by
  decide +kernel

/-- Goal of hole 153 of the hub size 8 presentation. -/
def goal153 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr89 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56
    (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr89 .pr59 (.cons6 .pr59 .pr69 (.cons .pr55 .pr55
    (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 153 of the hub size 8 presentation. -/
def hole153 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 3 2 (.one 4 0 (.one 5 2 (.one 6 4 (.two 2 7 6 .nil))))))))

theorem hole153_ok :
    checkScript theRedpart theDruleFork [] c2holes goal153.1 goal153.2.1 goal153.2.2 hole153 =
      true := by
  decide +kernel

/-- Goal of hole 154 of the hub size 8 presentation. -/
def goal154 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56
    (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons6 .pr59 .pr69 (.cons .pr55 .pr55
    (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 154 of the hub size 8 presentation. -/
def hole154 : Script :=
  (.split .hat 2 6 false false (.hubcap (.one 3 2 (.one 5 2 (.one 6 4 (.one 7 4 (.two 0 1 5 (.two 2
    4 3 .nil))))))) (.split .hat 4 5 true false (.hubcap (.one 3 2 (.one 4 1 (.one 5 2 (.one 6 4
    (.two 0 1 5 (.two 2 7 6 .nil))))))) (.split .spoke 0 6 false false (.hubcap (.one 3 2 (.one 4 2
    (.one 5 2 (.one 6 4 (.one 7 3 (.two 0 1 5 (.two 0 2 6 (.two 1 2 4 .nil))))))))) (.split .spoke
    2 6 true false (.hubcap (.one 0 1 (.one 1 2 (.one 2 1 (.one 3 2 (.one 4 2 (.one 5 2 (.one 6 4
    (.one 7 3 .nil))))))))) (.split .hat 1 5 false false (.hubcap (.one 3 2 (.one 4 2 (.one 5 2
    (.one 6 4 (.two 0 1 4 (.two 2 7 6 .nil))))))) (.hubcap (.one 3 2 (.one 4 2 (.one 5 2 (.one 6 4
    (.two 0 2 5 (.two 1 7 5 .nil))))))))))))

theorem hole154_ok :
    checkScript theRedpart theDruleFork [] c2holes goal154.1 goal154.2.1 goal154.2.2 hole154 =
      true := by
  decide +kernel

/-- Goal of hole 155 of the hub size 8 presentation. -/
def goal155 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr59 (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons .pr55 .pr55
    (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 155 of the hub size 8 presentation. -/
def hole155 : Script :=
  (.hubcap (.one 3 3 (.one 5 2 (.one 6 4 (.one 7 3 (.two 0 2 6 (.two 1 4 2 .nil)))))))

theorem hole155_ok :
    checkScript theRedpart theDruleFork [] c2holes goal155.1 goal155.2.1 goal155.2.2 hole155 =
      true := by
  decide +kernel

/-- Goal of hole 156 of the hub size 8 presentation. -/
def goal156 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr59 (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 (.cons .pr55 .pr55
    (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 156 of the hub size 8 presentation. -/
def hole156 : Script :=
  (.split .spoke 2 6 true false (.hubcap (.one 0 2 (.one 1 2 (.one 2 3 (.one 3 3 (.one 4 0 (.one 5
    2 (.one 6 4 (.one 7 4 .nil))))))))) (.split .spoke 4 7 false false (.hubcap (.one 0 3 (.one 1 2
    (.one 3 2 (.one 4 0 (.one 5 2 (.one 6 4 (.two 2 7 7 .nil)))))))) (.split .spoke 1 6 false false
    (.hubcap (.one 0 2 (.one 3 2 (.one 4 2 (.one 5 2 (.one 6 4 (.one 7 4 (.two 1 2 4 .nil))))))))
    (.split .hat 0 5 true false .reducible (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 3
    2 (.one 4 2 (.one 5 2 (.one 6 4 (.one 7 3 (.two 1 2 4 .nil)))))))) (.hubcap (.one 2 3 (.one 3 2
    (.one 4 2 (.one 5 2 (.one 6 4 (.one 7 3 (.two 0 1 4 .nil)))))))))))))

theorem hole156_ok :
    checkScript theRedpart theDruleFork [] c2holes goal156.1 goal156.2.1 goal156.2.2 hole156 =
      true := by
  decide +kernel

/-- Goal of hole 157 of the hub size 8 presentation. -/
def goal157 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr69 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 157 of the hub size 8 presentation. -/
def hole157 : Script :=
  (.hubcap (.one 3 3 (.one 4 0 (.one 5 2 (.one 6 3 (.two 0 1 5 (.two 2 7 7 .nil)))))))

theorem hole157_ok :
    checkScript theRedpart theDruleFork [] c2holes goal157.1 goal157.2.1 goal157.2.2 hole157 =
      true := by
  decide +kernel

/-- Goal of hole 158 of the hub size 8 presentation. -/
def goal158 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr79 (.cons .pr67 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 158 of the hub size 8 presentation. -/
def hole158 : Script :=
  (.hubcap (.one 2 1 (.one 3 3 (.one 6 3 (.one 7 4 (.two 0 1 4 (.two 4 5 5 .nil)))))))

theorem hole158_ok :
    checkScript theRedpart theDruleFork [] c2holes goal158.1 goal158.2.1 goal158.2.2 hole158 =
      true := by
  decide +kernel

/-- Goal of hole 159 of the hub size 8 presentation. -/
def goal159 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr56 (.cons .pr67 .pr79 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 159 of the hub size 8 presentation. -/
def hole159 : Script :=
  (.hubcap (.one 4 1 (.one 6 3 (.two 0 7 6 (.two 1 2 4 (.two 3 5 6 .nil))))))

theorem hole159_ok :
    checkScript theRedpart theDruleFork [] c2holes goal159.1 goal159.2.1 goal159.2.2 hole159 =
      true := by
  decide +kernel

/-- Goal of hole 160 of the hub size 8 presentation. -/
def goal160 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr79 .pr59
    (.cons .pr77 .pr59 (.cons .pr55 .pr56 (.cons .pr67 .pr56 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 160 of the hub size 8 presentation. -/
def hole160 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 3 (.one 3 3 (.one 6 3 (.one 7
    3 (.two 4 5 5 .nil)))))))) (.split .spoke 1 7 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2
    2 (.one 3 3 (.one 4 3 (.one 5 3 (.one 6 3 (.one 7 4 .nil))))))))) (.split .spoke 4 6 false
    false (.hubcap (.one 0 2 (.one 1 2 (.one 2 3 (.one 3 2 (.one 6 3 (.one 7 4 (.two 4 5 4
    .nil)))))))) (.split .fan1 4 5 true false .reducible (.split .spoke 5 7 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 3 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4 .nil)))))))))
    (.split .hat 1 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 3 (.one 3 3 (.one 6 3 (.one 7
    4 (.two 4 5 5 .nil)))))))) (.split .hat 1 5 true false (.hubcap (.one 0 2 (.one 3 3 (.one 6 3
    (.one 7 4 (.two 1 2 3 (.two 4 5 5 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 2
    (.one 1 1 (.one 2 2 (.one 3 3 (.one 6 3 (.one 7 4 (.two 4 5 5 .nil)))))))) (.split .hat 3 5
    false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 3 (.one 4 2 (.one 5 3 (.one 6 3
    (.one 7 4 .nil))))))))) (.split .hat 4 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 3
    (.one 3 2 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 4 .nil))))))))) (.hubcap (.one 0 2 (.one 1 1
    (.one 2 3 (.one 3 3 (.one 4 3 (.one 5 1 (.one 6 3 (.one 7 4 .nil)))))))))))))))))))

theorem hole160_ok :
    checkScript theRedpart theDruleFork [] c2holes goal160.1 goal160.2.1 goal160.2.2 hole160 =
      true := by
  decide +kernel

/-- Goal of hole 161 of the hub size 8 presentation. -/
def goal161 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr79 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr56 (.cons .pr67 .pr56 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 161 of the hub size 8 presentation. -/
def hole161 : Script :=
  (.split .fan1 2 5 true false .reducible (.split .spoke 1 7 false false (.hubcap (.one 0 2 (.one 1
    0 (.one 2 3 (.one 3 4 (.one 6 3 (.one 7 4 (.two 4 5 4 .nil)))))))) (.split .hat 3 5 false false
    (.hubcap (.one 2 2 (.one 3 3 (.one 6 3 (.one 7 4 (.two 0 1 4 (.two 4 5 4 .nil))))))) (.split
    .spoke 4 6 false false (.hubcap (.one 2 3 (.one 3 3 (.one 6 3 (.one 7 4 (.two 0 1 4 (.two 4 5 3
    .nil))))))) (.split .fan1 4 5 true false .reducible (.split .spoke 0 6 false false (.hubcap
    (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3 (.two 0 1 4 .nil)))))))) (.split
    .hat 1 5 true false .reducible (.split .hat 1 6 false false (.hubcap (.one 0 2 (.one 2 3 (.one
    3 4 (.one 4 3 (.one 5 0 (.one 6 3 (.two 1 7 5 .nil)))))))) (.split .hat 2 5 false false
    (.hubcap (.one 0 2 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4 (.two 1 2 4 .nil))))))))
    (.hubcap (.one 0 2 (.one 1 2 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3
    .nil))))))))))))))))))

theorem hole161_ok :
    checkScript theRedpart theDruleFork [] c2holes goal161.1 goal161.2.1 goal161.2.2 hole161 =
      true := by
  decide +kernel

/-- Goal of hole 162 of the hub size 8 presentation. -/
def goal162 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr79
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 162 of the hub size 8 presentation. -/
def hole162 : Script :=
  (.hubcap (.one 0 2 (.one 6 3 (.two 1 2 5 (.two 3 5 4 (.two 4 7 6 .nil))))))

theorem hole162_ok :
    checkScript theRedpart theDruleFork [] c2holes goal162.1 goal162.2.1 goal162.2.2 hole162 =
      true := by
  decide +kernel

/-- Goal of hole 163 of the hub size 8 presentation. -/
def goal163 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56
    (.cons .pr67 .pr79 (.cons .pr55 .pr59 (.cons .pr67 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 163 of the hub size 8 presentation. -/
def hole163 : Script :=
  (.hubcap (.one 6 3 (.two 3 5 4 (.two 4 7 6 (.two 0 1 5 (.two 0 2 6 (.two 1 2 4 .nil)))))))

theorem hole163_ok :
    checkScript theRedpart theDruleFork [] c2holes goal163.1 goal163.2.1 goal163.2.2 hole163 =
      true := by
  decide +kernel

/-- Goal of hole 164 of the hub size 8 presentation. -/
def goal164 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr69 (.cons .pr67 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 164 of the hub size 8 presentation. -/
def hole164 : Script :=
  (.hubcap (.one 4 2 (.one 6 3 (.two 0 1 5 (.two 2 7 6 (.two 3 5 4 .nil))))))

theorem hole164_ok :
    checkScript theRedpart theDruleFork [] c2holes goal164.1 goal164.2.1 goal164.2.2 hole164 =
      true := by
  decide +kernel

/-- Goal of hole 165 of the hub size 8 presentation. -/
def goal165 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr55 .pr55 (.cons .pr67 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 165 of the hub size 8 presentation. -/
def hole165 : Script :=
  (.hubcap (.one 0 2 (.one 3 4 (.one 6 3 (.one 7 3 (.two 1 2 5 (.two 4 5 3 .nil)))))))

theorem hole165_ok :
    checkScript theRedpart theDruleFork [] c2holes goal165.1 goal165.2.1 goal165.2.2 hole165 =
      true := by
  decide +kernel

/-- The goals of the holes of part 4. -/
def part4Holes : List ScriptGoal :=
  [goal126, goal127, goal128, goal129, goal130, goal131, goal132, goal133, goal134, goal135,
    goal136, goal137, goal138, goal139, goal140, goal141, goal142, goal143, goal144, goal145,
    goal146, goal147, goal148, goal149, goal150, goal151, goal152, goal153, goal154, goal155,
    goal156, goal157, goal158, goal159, goal160, goal161, goal162, goal163, goal164, goal165]

theorem part4Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part4Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole126_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole127_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole128_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole129_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole130_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole131_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole132_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole133_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole134_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole135_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole136_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole137_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole138_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole139_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole140_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole141_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole142_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole143_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole144_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole145_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole146_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole147_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole148_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole149_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole150_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole151_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole152_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole153_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole154_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole155_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole156_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole157_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole158_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole159_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole160_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole161_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole162_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole163_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole164_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole165_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
