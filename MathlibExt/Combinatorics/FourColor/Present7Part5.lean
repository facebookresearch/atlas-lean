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
# Presentation for hub size 7, part 5

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 153 of the hub size 7 presentation. -/
def goal153 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr59
    .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr66 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 153 of the hub size 7 presentation. -/
def hole153 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 0 (.two 1 3 4 .nil)))))))

theorem hole153_ok :
    checkScript theRedpart theDruleFork [] c2holes goal153.1 goal153.2.1 goal153.2.2 hole153 =
      true := by
  decide +kernel

/-- Goal of hole 154 of the hub size 7 presentation. -/
def goal154 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr66 (.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 154 of the hub size 7 presentation. -/
def hole154 : Script :=
  (.split .hat 2 5 true false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 0 (.two 1 3
    4 .nil))))))) (.split .hat 2 6 true false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 4 2
    (.one 5 0 (.two 3 6 3 .nil))))))) (.split .hat 1 6 false false (.hubcap (.one 0 2 (.one 1 0
    (.one 2 2 (.one 4 2 (.one 5 0 (.two 3 6 4 .nil))))))) (.split .hat 3 5 false false (.hubcap
    (.one 0 2 (.one 1 1 (.one 2 2 (.one 4 2 (.one 5 0 (.two 3 6 3 .nil))))))) (.hubcap (.one 0 2
    (.one 1 0 (.one 2 2 (.one 4 2 (.one 5 0 (.two 3 6 4 .nil)))))))))))

theorem hole154_ok :
    checkScript theRedpart theDruleFork [] c2holes goal154.1 goal154.2.1 goal154.2.2 hole154 =
      true := by
  decide +kernel

/-- Goal of hole 155 of the hub size 7 presentation. -/
def goal155 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 155 of the hub size 7 presentation. -/
def hole155 : Script :=
  (.split .hat 1 6 true false (.hubcapCut (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 (-1) (.one 6 1
    (.two 1 3 4 .nil)))))) [.leaf, .leaf, .leaf, .leaf, .leaf, (.node .leaf (.node (.hole 3) (.hole
    4)))]) (.split .hat 2 5 false false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 (-1) (.two 1
    3 4 (.two 1 6 2 (.two 3 6 5 .nil)))))))) (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 (-1)
    (.one 6 1 (.two 1 3 4 .nil)))))))))

theorem hole155_ok :
    checkScript theRedpart theDruleFork [] c2holes goal155.1 goal155.2.1 goal155.2.2 hole155 =
      true := by
  decide +kernel

/-- Goal of hole 156 of the hub size 7 presentation. -/
def goal156 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons
    .pr89 .pr59 .nil))))))))

/-- Hole 156 of the hub size 7 presentation. -/
def hole156 : Script :=
  (.similar 0 2 true)

theorem hole156_ok :
    checkScript theRedpart theDruleFork [] c2holes goal156.1 goal156.2.1 goal156.2.2 hole156 =
      true := by
  decide +kernel

/-- Goal of hole 157 of the hub size 7 presentation. -/
def goal157 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr55 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 157 of the hub size 7 presentation. -/
def hole157 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 0 (.one 4 2 (.one 6 (-1) (.two 1 5 5 .nil)))))))

theorem hole157_ok :
    checkScript theRedpart theDruleFork [] c2holes goal157.1 goal157.2.1 goal157.2.2 hole157 =
      true := by
  decide +kernel

/-- Goal of hole 158 of the hub size 7 presentation. -/
def goal158 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr55 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 158 of the hub size 7 presentation. -/
def hole158 : Script :=
  (.split .hat 4 5 true false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 1 (.one 6 (-1) (.two 1
    3 4 .nil))))))) (.split .hat 0 5 true false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0
    (.one 6 0 (.two 1 3 4 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 2 (.one 2 2
    (.one 4 2 (.two 1 3 3 (.two 5 6 1 .nil)))))) (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 1
    (.one 6 (-1) (.two 1 3 4 .nil))))))))))

theorem hole158_ok :
    checkScript theRedpart theDruleFork [] c2holes goal158.1 goal158.2.1 goal158.2.2 hole158 =
      true := by
  decide +kernel

/-- Goal of hole 159 of the hub size 7 presentation. -/
def goal159 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr55 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 159 of the hub size 7 presentation. -/
def hole159 : Script :=
  (.similar 0 2 true)

theorem hole159_ok :
    checkScript theRedpart theDruleFork [] c2holes goal159.1 goal159.2.1 goal159.2.2 hole159 =
      true := by
  decide +kernel

/-- Goal of hole 160 of the hub size 7 presentation. -/
def goal160 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr55 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons
    .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 160 of the hub size 7 presentation. -/
def hole160 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 0 (.two 1 3 4 .nil)))))))

theorem hole160_ok :
    checkScript theRedpart theDruleFork [] c2holes goal160.1 goal160.2.1 goal160.2.2 hole160 =
      true := by
  decide +kernel

/-- Goal of hole 161 of the hub size 7 presentation. -/
def goal161 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr55 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons
    .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 161 of the hub size 7 presentation. -/
def hole161 : Script :=
  (.split .hat 4 5 true false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 0 (.two 1 3
    4 .nil))))))) (.split .hat 2 5 false true (.split .hat 2 6 true false (.hubcap (.one 0 2 (.one
    1 1 (.one 2 2 (.one 3 1 (.one 4 2 (.one 5 1 (.one 6 1 .nil)))))))) (.split .hat 1 6 false false
    (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 6 1 (.two 3 5 3 .nil))))))) (.split .hat
    3 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 1 (.one 4 2 (.one 5 1 (.one 6 1
    .nil)))))))) (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 3 (.one 4 2 (.one 5 0 (.one 6 1
    .nil))))))))))) (.split .hat 3 5 false false (.similar 0 2 true) (.split .fan1 3 5 true false
    .reducible (.split .fan2 1 5 true false .reducible (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one
    3 2 (.one 4 2 (.one 5 0 (.one 6 0 .nil)))))))))))))

theorem hole161_ok :
    checkScript theRedpart theDruleFork [] c2holes goal161.1 goal161.2.1 goal161.2.2 hole161 =
      true := by
  decide +kernel

/-- Goal of hole 162 of the hub size 7 presentation. -/
def goal162 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 162 of the hub size 7 presentation. -/
def hole162 : Script :=
  (.hubcap (.one 0 3 (.one 2 2 (.one 3 0 (.one 4 2 (.one 5 0 (.two 1 6 3 .nil)))))))

theorem hole162_ok :
    checkScript theRedpart theDruleFork [] c2holes goal162.1 goal162.2.1 goal162.2.2 hole162 =
      true := by
  decide +kernel

/-- Goal of hole 163 of the hub size 7 presentation. -/
def goal163 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 163 of the hub size 7 presentation. -/
def hole163 : Script :=
  (.split .hat 0 5 true false .reducible (.split .hat 3 5 false false (.hubcap (.one 0 2 (.one 1
    (-1) (.one 2 2 (.one 3 4 (.one 4 3 (.one 5 (-1) (.one 6 1 .nil)))))))) (.hubcap (.one 0 2 (.one
    1 (-2) (.one 2 3 (.one 3 5 (.one 6 1 (.two 4 5 1 .nil)))))))))

theorem hole163_ok :
    checkScript theRedpart theDruleFork [] c2holes goal163.1 goal163.2.1 goal163.2.2 hole163 =
      true := by
  decide +kernel

/-- Goal of hole 164 of the hub size 7 presentation. -/
def goal164 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr55 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 164 of the hub size 7 presentation. -/
def hole164 : Script :=
  (.hubcapCut (.one 0 3 (.one 1 (-1) (.one 2 2 (.one 4 2 (.one 6 3 (.two 3 5 1 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, .leaf, (.node (.hole 5) (.node (.hole 6) (.node (.hole 7) (.node (.hole 8)
    (.node (.hole 9) (.hole 10))))))])

theorem hole164_ok :
    checkScript theRedpart theDruleFork [] c2holes goal164.1 goal164.2.1 goal164.2.2 hole164 =
      true := by
  decide +kernel

/-- Goal of hole 165 of the hub size 7 presentation. -/
def goal165 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 165 of the hub size 7 presentation. -/
def hole165 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.two 1 6 3 (.two 3 5 1 .nil))))))

theorem hole165_ok :
    checkScript theRedpart theDruleFork [] c2holes goal165.1 goal165.2.1 goal165.2.2 hole165 =
      true := by
  decide +kernel

/-- Goal of hole 166 of the hub size 7 presentation. -/
def goal166 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons
    .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 166 of the hub size 7 presentation. -/
def hole166 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 (-1) (.two 1 3 4 (.two 1 6 2 (.two 3 6 5
    .nil))))))))

theorem hole166_ok :
    checkScript theRedpart theDruleFork [] c2holes goal166.1 goal166.2.1 goal166.2.2 hole166 =
      true := by
  decide +kernel

/-- Goal of hole 167 of the hub size 7 presentation. -/
def goal167 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons
    .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr55 .nil))))))))

/-- Hole 167 of the hub size 7 presentation. -/
def hole167 : Script :=
  .reducible

theorem hole167_ok :
    checkScript theRedpart theDruleFork [] c2holes goal167.1 goal167.2.1 goal167.2.2 hole167 =
      true := by
  decide +kernel

/-- Goal of hole 168 of the hub size 7 presentation. -/
def goal168 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr69
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr89 .pr69 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons
    .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 168 of the hub size 7 presentation. -/
def hole168 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 6 1 (.two 3 5 3 .nil)))))))

theorem hole168_ok :
    checkScript theRedpart theDruleFork [] c2holes goal168.1 goal168.2.1 goal168.2.2 hole168 =
      true := by
  decide +kernel

/-- Goal of hole 169 of the hub size 7 presentation. -/
def goal169 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr89 .pr55 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons
    .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 169 of the hub size 7 presentation. -/
def hole169 : Script :=
  (.split .hat 3 5 false false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.two 1 6 2 (.two 3 5 2
    .nil)))))) (.split .hat 0 6 true false .reducible (.split .spoke 1 8 false false (.hubcap (.one
    0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 6 1 (.two 3 5 3 .nil))))))) (.split .hat 2 5 false
    false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 6 1 (.two 3 5 3 .nil)))))))
    (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 2 (.one 4 2 (.one 5 0 (.one 6 1 .nil))))))))))))

theorem hole169_ok :
    checkScript theRedpart theDruleFork [] c2holes goal169.1 goal169.2.1 goal169.2.2 hole169 =
      true := by
  decide +kernel

/-- Goal of hole 170 of the hub size 7 presentation. -/
def goal170 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 170 of the hub size 7 presentation. -/
def hole170 : Script :=
  .reducible

theorem hole170_ok :
    checkScript theRedpart theDruleFork [] c2holes goal170.1 goal170.2.1 goal170.2.2 hole170 =
      true := by
  decide +kernel

/-- Goal of hole 171 of the hub size 7 presentation. -/
def goal171 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 171 of the hub size 7 presentation. -/
def hole171 : Script :=
  .reducible

theorem hole171_ok :
    checkScript theRedpart theDruleFork [] c2holes goal171.1 goal171.2.1 goal171.2.2 hole171 =
      true := by
  decide +kernel

/-- Goal of hole 172 of the hub size 7 presentation. -/
def goal172 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons .pr59 .pr56
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr56 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 172 of the hub size 7 presentation. -/
def hole172 : Script :=
  .reducible

theorem hole172_ok :
    checkScript theRedpart theDruleFork [] c2holes goal172.1 goal172.2.1 goal172.2.2 hole172 =
      true := by
  decide +kernel

/-- Goal of hole 173 of the hub size 7 presentation. -/
def goal173 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr79 (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 173 of the hub size 7 presentation. -/
def hole173 : Script :=
  .reducible

theorem hole173_ok :
    checkScript theRedpart theDruleFork [] c2holes goal173.1 goal173.2.1 goal173.2.2 hole173 =
      true := by
  decide +kernel

/-- Goal of hole 174 of the hub size 7 presentation. -/
def goal174 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons .pr77 .pr79
    (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons6 .pr59 .pr55
    .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr79 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons6 .pr59 .pr55 .nil))))))))

/-- Hole 174 of the hub size 7 presentation. -/
def hole174 : Script :=
  .reducible

theorem hole174_ok :
    checkScript theRedpart theDruleFork [] c2holes goal174.1 goal174.2.1 goal174.2.2 hole174 =
      true := by
  decide +kernel

/-- Goal of hole 175 of the hub size 7 presentation. -/
def goal175 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr79 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 175 of the hub size 7 presentation. -/
def hole175 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 4 2 (.one 6 2 (.two 3 5 1 .nil)))))))

theorem hole175_ok :
    checkScript theRedpart theDruleFork [] c2holes goal175.1 goal175.2.1 goal175.2.2 hole175 =
      true := by
  decide +kernel

/-- Goal of hole 176 of the hub size 7 presentation. -/
def goal176 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 176 of the hub size 7 presentation. -/
def hole176 : Script :=
  (.split .spoke 1 6 true false .reducible (.split .hat 1 5 true false .reducible (.split .hat 2 5
    true false .reducible (.split .spoke 5 7 true false (.hubcap (.one 0 2 (.one 3 4 (.one 6 1
    (.two 1 2 2 (.two 4 5 1 .nil)))))) (.split .hat 2 6 true false (.hubcap (.one 0 2 (.one 1 0
    (.one 2 2 (.one 3 4 (.one 4 3 (.one 5 (-2) (.one 6 1 .nil)))))))) (.split .hat 3 5 false false
    (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 4 (.one 4 3 (.one 5 (-2) (.one 6 1 .nil))))))))
    (.hubcap (.one 0 2 (.one 1 (-2) (.one 2 3 (.one 3 5 (.one 4 3 (.one 5 (-2) (.one 6 1
    .nil))))))))))))))

theorem hole176_ok :
    checkScript theRedpart theDruleFork [] c2holes goal176.1 goal176.2.1 goal176.2.2 hole176 =
      true := by
  decide +kernel

/-- Goal of hole 177 of the hub size 7 presentation. -/
def goal177 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 177 of the hub size 7 presentation. -/
def hole177 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 0 (.one 4 2 (.one 6 1 (.two 1 5 3 .nil)))))))

theorem hole177_ok :
    checkScript theRedpart theDruleFork [] c2holes goal177.1 goal177.2.1 goal177.2.2 hole177 =
      true := by
  decide +kernel

/-- Goal of hole 178 of the hub size 7 presentation. -/
def goal178 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons
    .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 178 of the hub size 7 presentation. -/
def hole178 : Script :=
  (.hubcapCut (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 (-1) (.one 6 1 (.two 1 3 4 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, .leaf, (.node (.hole 11) (.node (.hole 12) (.node (.hole 13) (.hole
    14))))])

theorem hole178_ok :
    checkScript theRedpart theDruleFork [] c2holes goal178.1 goal178.2.1 goal178.2.2 hole178 =
      true := by
  decide +kernel

/-- Goal of hole 179 of the hub size 7 presentation. -/
def goal179 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons
    .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr55 .nil))))))))

/-- Hole 179 of the hub size 7 presentation. -/
def hole179 : Script :=
  .reducible

theorem hole179_ok :
    checkScript theRedpart theDruleFork [] c2holes goal179.1 goal179.2.1 goal179.2.2 hole179 =
      true := by
  decide +kernel

/-- Goal of hole 180 of the hub size 7 presentation. -/
def goal180 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr55
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons
    .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 180 of the hub size 7 presentation. -/
def hole180 : Script :=
  (.hubcapCut (.one 0 2 (.one 2 2 (.one 4 2 (.one 6 1 (.two 1 3 4 (.two 1 5 3 (.two 3 5 0
    .nil))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf])

theorem hole180_ok :
    checkScript theRedpart theDruleFork [] c2holes goal180.1 goal180.2.1 goal180.2.2 hole180 =
      true := by
  decide +kernel

/-- Goal of hole 181 of the hub size 7 presentation. -/
def goal181 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons
    .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 181 of the hub size 7 presentation. -/
def hole181 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 1 (.two 1 3 3 .nil)))))))

theorem hole181_ok :
    checkScript theRedpart theDruleFork [] c2holes goal181.1 goal181.2.1 goal181.2.2 hole181 =
      true := by
  decide +kernel

/-- Goal of hole 182 of the hub size 7 presentation. -/
def goal182 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr77 .pr69 (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons
    .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 182 of the hub size 7 presentation. -/
def hole182 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 (-1) (.one 6 1 (.two 1 3 4 .nil)))))))

theorem hole182_ok :
    checkScript theRedpart theDruleFork [] c2holes goal182.1 goal182.2.1 goal182.2.2 hole182 =
      true := by
  decide +kernel

/-- Goal of hole 183 of the hub size 7 presentation. -/
def goal183 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr56 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr77 .pr69 (.cons .pr55 .pr66 (.cons .pr77 .pr59 (.cons
    .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 183 of the hub size 7 presentation. -/
def hole183 : Script :=
  (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 4 2 (.one 6 1 (.two 3 5 2 .nil)))))))

theorem hole183_ok :
    checkScript theRedpart theDruleFork [] c2holes goal183.1 goal183.2.1 goal183.2.2 hole183 =
      true := by
  decide +kernel

/-- Goal of hole 184 of the hub size 7 presentation. -/
def goal184 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr77 .pr69 (.cons .pr55 .pr79 (.cons .pr77 .pr59 (.cons
    .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 184 of the hub size 7 presentation. -/
def hole184 : Script :=
  (.split .hat 1 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 6 1 (.two 3 5
    3 .nil))))))) (.split .hat 3 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 4 2
    (.one 6 1 (.two 3 5 2 .nil))))))) (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 6 1
    (.two 3 5 3 .nil)))))))))

theorem hole184_ok :
    checkScript theRedpart theDruleFork [] c2holes goal184.1 goal184.2.1 goal184.2.2 hole184 =
      true := by
  decide +kernel

/-- Goal of hole 185 of the hub size 7 presentation. -/
def goal185 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 185 of the hub size 7 presentation. -/
def hole185 : Script :=
  (.split .spoke 3 7 true false (.hubcap (.one 0 3 (.one 4 2 (.one 6 1 (.two 1 5 2 (.two 2 3 2
    .nil)))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2 3 (.one 3 (-1)
    (.one 4 2 (.one 5 (-1) (.one 6 1 .nil)))))))) (.split .hat 0 6 true false .reducible (.split
    .fan1 1 5 true false .reducible (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one
    2 2 (.one 3 (-1) (.one 4 2 (.one 5 (-2) (.one 6 1 .nil)))))))) (.hubcap (.one 0 3 (.one 1 5
    (.one 2 3 (.one 3 (-2) (.one 4 2 (.one 5 (-2) (.one 6 1 .nil)))))))))))))

theorem hole185_ok :
    checkScript theRedpart theDruleFork [] c2holes goal185.1 goal185.2.1 goal185.2.2 hole185 =
      true := by
  decide +kernel

/-- Goal of hole 186 of the hub size 7 presentation. -/
def goal186 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 186 of the hub size 7 presentation. -/
def hole186 : Script :=
  (.similar 0 2 true)

theorem hole186_ok :
    checkScript theRedpart theDruleFork [] c2holes goal186.1 goal186.2.1 goal186.2.2 hole186 =
      true := by
  decide +kernel

/-- Goal of hole 187 of the hub size 7 presentation. -/
def goal187 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 187 of the hub size 7 presentation. -/
def hole187 : Script :=
  .reducible

theorem hole187_ok :
    checkScript theRedpart theDruleFork [] c2holes goal187.1 goal187.2.1 goal187.2.2 hole187 =
      true := by
  decide +kernel

/-- Goal of hole 188 of the hub size 7 presentation. -/
def goal188 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 188 of the hub size 7 presentation. -/
def hole188 : Script :=
  .reducible

theorem hole188_ok :
    checkScript theRedpart theDruleFork [] c2holes goal188.1 goal188.2.1 goal188.2.2 hole188 =
      true := by
  decide +kernel

/-- Goal of hole 189 of the hub size 7 presentation. -/
def goal189 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr55 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 189 of the hub size 7 presentation. -/
def hole189 : Script :=
  .reducible

theorem hole189_ok :
    checkScript theRedpart theDruleFork [] c2holes goal189.1 goal189.2.1 goal189.2.2 hole189 =
      true := by
  decide +kernel

/-- Goal of hole 190 of the hub size 7 presentation. -/
def goal190 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons
    .pr66 .pr55 .nil))))))))

/-- Hole 190 of the hub size 7 presentation. -/
def hole190 : Script :=
  .reducible

theorem hole190_ok :
    checkScript theRedpart theDruleFork [] c2holes goal190.1 goal190.2.1 goal190.2.2 hole190 =
      true := by
  decide +kernel

/-- Goal of hole 191 of the hub size 7 presentation. -/
def goal191 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons
    .pr66 .pr69 .nil))))))))

/-- Hole 191 of the hub size 7 presentation. -/
def hole191 : Script :=
  .reducible

theorem hole191_ok :
    checkScript theRedpart theDruleFork [] c2holes goal191.1 goal191.2.1 goal191.2.2 hole191 =
      true := by
  decide +kernel

/-- Goal of hole 192 of the hub size 7 presentation. -/
def goal192 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons
    .pr66 .pr69 .nil))))))))

/-- Hole 192 of the hub size 7 presentation. -/
def hole192 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 1 (.one 6 1 (.two 1 3 2 .nil)))))))

theorem hole192_ok :
    checkScript theRedpart theDruleFork [] c2holes goal192.1 goal192.2.1 goal192.2.2 hole192 =
      true := by
  decide +kernel

/-- Goal of hole 193 of the hub size 7 presentation. -/
def goal193 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 193 of the hub size 7 presentation. -/
def hole193 : Script :=
  (.similar 0 5 false)

theorem hole193_ok :
    checkScript theRedpart theDruleFork [] c2holes goal193.1 goal193.2.1 goal193.2.2 hole193 =
      true := by
  decide +kernel

/-- Goal of hole 194 of the hub size 7 presentation. -/
def goal194 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr66 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr99 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 194 of the hub size 7 presentation. -/
def hole194 : Script :=
  (.hubcap (.one 0 2 (.one 1 4 (.one 4 0 (.one 5 0 (.one 6 1 (.two 2 3 3 .nil)))))))

theorem hole194_ok :
    checkScript theRedpart theDruleFork [] c2holes goal194.1 goal194.2.1 goal194.2.2 hole194 =
      true := by
  decide +kernel

/-- The goals of the holes of part 5. -/
def part5Holes : List ScriptGoal :=
  [goal153, goal154, goal155, goal156, goal157, goal158, goal159, goal160, goal161, goal162,
    goal163, goal164, goal165, goal166, goal167, goal168, goal169, goal170, goal171, goal172,
    goal173, goal174, goal175, goal176, goal177, goal178, goal179, goal180, goal181, goal182,
    goal183, goal184, goal185, goal186, goal187, goal188, goal189, goal190, goal191, goal192,
    goal193, goal194]

theorem part5Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part5Holes, g.Holds := by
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
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole166_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole167_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole168_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole169_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole170_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole171_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole172_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole173_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole174_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole175_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole176_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole177_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole178_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole179_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole180_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole181_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole182_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole183_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole184_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole185_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole186_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole187_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole188_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole189_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole190_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole191_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole192_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole193_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole194_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
