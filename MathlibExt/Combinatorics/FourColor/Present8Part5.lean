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
# Presentation for hub size 8, part 5

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the presentation script for hub size 8, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Goal of hole 166 of the hub size 8 presentation. -/
def goal166 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56
    (.cons .pr77 .pr56 (.cons .pr55 .pr55 (.cons .pr67 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 166 of the hub size 8 presentation. -/
def hole166 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 3 2 (.one 4 2 (.one 5 2 (.one 6 3 (.one 7 3 (.two 0
    1 5 (.two 0 2 7 (.two 1 2 5 .nil))))))))) (.split .fan1 4 5 true false .reducible (.split
    .spoke 5 7 false false (.hubcap (.one 0 4 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3
    (.two 1 2 4 .nil)))))))) (.split .hat 5 5 true false .reducible (.split .hat 6 5 true false
    .reducible (.split .spoke 0 6 false false (.hubcap (.one 1 0 (.one 3 3 (.one 4 3 (.one 5 1
    (.one 6 3 (.one 7 3 (.two 0 2 6 .nil)))))))) (.split .hat 0 5 true false .reducible (.split
    .hat 1 5 false false (.hubcap (.one 3 3 (.one 4 3 (.one 5 1 (.one 6 3 (.one 7 3 (.two 0 1 4
    (.two 0 2 7 (.two 1 2 4 .nil))))))))) (.hubcap (.one 1 1 (.one 3 3 (.one 4 3 (.one 5 1 (.one 6
    3 (.one 7 3 (.two 0 2 6 .nil))))))))))))))))

theorem hole166_ok :
    checkScript theRedpart theDruleFork [] c2holes goal166.1 goal166.2.1 goal166.2.2 hole166 =
      true := by
  decide +kernel

/-- Goal of hole 167 of the hub size 8 presentation. -/
def goal167 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 167 of the hub size 8 presentation. -/
def hole167 : Script :=
  (.hubcap (.one 0 4 (.one 3 3 (.one 5 0 (.one 6 3 (.two 1 2 5 (.two 4 7 5 .nil)))))))

theorem hole167_ok :
    checkScript theRedpart theDruleFork [] c2holes goal167.1 goal167.2.1 goal167.2.2 hole167 =
      true := by
  decide +kernel

/-- Goal of hole 168 of the hub size 8 presentation. -/
def goal168 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 168 of the hub size 8 presentation. -/
def hole168 : Script :=
  (.hubcap (.one 6 3 (.two 4 5 3 (.two 0 1 5 (.two 0 3 6 (.two 1 2 5 (.two 2 7 7 (.two 3 7 6
    .nil))))))))

theorem hole168_ok :
    checkScript theRedpart theDruleFork [] c2holes goal168.1 goal168.2.1 goal168.2.2 hole168 =
      true := by
  decide +kernel

/-- Goal of hole 169 of the hub size 8 presentation. -/
def goal169 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr79
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 169 of the hub size 8 presentation. -/
def hole169 : Script :=
  (.hubcap (.one 6 3 (.two 0 3 4 (.two 4 5 5 (.two 1 2 5 (.two 1 7 5 (.two 2 7 7 .nil)))))))

theorem hole169_ok :
    checkScript theRedpart theDruleFork [] c2holes goal169.1 goal169.2.1 goal169.2.2 hole169 =
      true := by
  decide +kernel

/-- Goal of hole 170 of the hub size 8 presentation. -/
def goal170 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56
    (.cons .pr67 .pr79 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 170 of the hub size 8 presentation. -/
def hole170 : Script :=
  (.hubcap (.one 6 3 (.two 2 7 5 (.two 4 5 5 (.two 0 1 5 (.two 0 3 6 (.two 1 3 4 .nil)))))))

theorem hole170_ok :
    checkScript theRedpart theDruleFork [] c2holes goal170.1 goal170.2.1 goal170.2.2 hole170 =
      true := by
  decide +kernel

/-- Goal of hole 171 of the hub size 8 presentation. -/
def goal171 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr56 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr66 .nil)))))))))

/-- Hole 171 of the hub size 8 presentation. -/
def hole171 : Script :=
  (.split .hat 6 5 true false .reducible (.split .hat 0 5 true false .reducible (.split .spoke 0 6
    false false (.hubcap (.one 1 2 (.one 3 3 (.one 6 3 (.one 7 3 (.two 0 2 5 (.two 4 5 4
    .nil))))))) (.split .spoke 2 6 true false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 2
    (.one 4 1 (.one 5 3 (.one 6 3 (.one 7 3 .nil))))))))) (.split .hat 1 5 false false (.hubcap
    (.one 0 4 (.one 3 2 (.one 6 3 (.one 7 3 (.two 1 2 4 (.two 4 5 4 .nil))))))) (.hubcap (.one 2 3
    (.one 3 2 (.one 6 3 (.one 7 3 (.two 0 1 5 (.two 4 5 4 .nil))))))))))))

theorem hole171_ok :
    checkScript theRedpart theDruleFork [] c2holes goal171.1 goal171.2.1 goal171.2.2 hole171 =
      true := by
  decide +kernel

/-- Goal of hole 172 of the hub size 8 presentation. -/
def goal172 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr79 (.cons .pr55 .pr59
    (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 172 of the hub size 8 presentation. -/
def hole172 : Script :=
  (.hubcap (.one 6 3 (.two 3 5 4 (.two 4 7 5 (.two 0 1 5 (.two 0 2 7 (.two 1 2 5 .nil)))))))

theorem hole172_ok :
    checkScript theRedpart theDruleFork [] c2holes goal172.1 goal172.2.1 goal172.2.2 hole172 =
      true := by
  decide +kernel

/-- Goal of hole 173 of the hub size 8 presentation. -/
def goal173 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr69 (.cons .pr66 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr56 (.cons .pr55 .pr59
    (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 173 of the hub size 8 presentation. -/
def hole173 : Script :=
  (.split .hat 3 5 false false (.hubcap (.one 0 3 (.one 3 2 (.one 4 1 (.one 5 4 (.one 6 3 (.one 7 3
    (.two 1 2 4 .nil)))))))) (.split .spoke 2 6 true false (.hubcap (.one 0 2 (.one 1 2 (.one 2 4
    (.one 3 3 (.one 4 2 (.one 5 0 (.one 6 3 (.one 7 3 .nil))))))))) (.split .spoke 0 6 false false
    (.hubcap (.one 0 3 (.one 1 0 (.one 2 4 (.one 3 2 (.one 6 3 (.one 7 3 (.two 4 5 5 .nil))))))))
    (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 3 2 (.one 6 3 (.one 7 3 (.two 1 2 4 (.two
    4 5 5 .nil))))))) (.hubcap (.one 2 3 (.one 3 2 (.one 6 3 (.one 7 3 (.two 0 1 4 (.two 4 5 5
    .nil)))))))))))

theorem hole173_ok :
    checkScript theRedpart theDruleFork [] c2holes goal173.1 goal173.2.1 goal173.2.2 hole173 =
      true := by
  decide +kernel

/-- Goal of hole 174 of the hub size 8 presentation. -/
def goal174 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr55 (.cons .pr66 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr56 (.cons .pr55 .pr59
    (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 174 of the hub size 8 presentation. -/
def hole174 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 3 2 (.one 6 3 (.one 7 3 (.two 4 5 5 (.two 0 1 5
    (.two 0 2 6 (.two 1 2 4 .nil)))))))) (.split .spoke 2 6 true false .reducible (.split .hat 3 5
    true false .reducible (.split .fan1 0 5 true false .reducible (.split .hat 1 5 false false
    (.hubcap (.one 2 2 (.one 3 2 (.one 4 1 (.one 5 4 (.one 6 3 (.one 7 4 (.two 0 1 4 .nil))))))))
    (.hubcap (.one 1 1 (.one 3 2 (.one 4 1 (.one 5 4 (.one 6 3 (.one 7 4 (.two 0 2 5
    .nil)))))))))))))

theorem hole174_ok :
    checkScript theRedpart theDruleFork [] c2holes goal174.1 goal174.2.1 goal174.2.2 hole174 =
      true := by
  decide +kernel

/-- Goal of hole 175 of the hub size 8 presentation. -/
def goal175 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 175 of the hub size 8 presentation. -/
def hole175 : Script :=
  (.similar 0 2 true)

theorem hole175_ok :
    checkScript theRedpart theDruleFork [] c2holes goal175.1 goal175.2.1 goal175.2.2 hole175 =
      true := by
  decide +kernel

/-- Goal of hole 176 of the hub size 8 presentation. -/
def goal176 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 176 of the hub size 8 presentation. -/
def hole176 : Script :=
  (.hubcap (.one 0 5 (.one 1 3 (.one 2 1 (.one 3 0 (.one 4 1 (.one 7 4 (.two 5 6 6 .nil))))))))

theorem hole176_ok :
    checkScript theRedpart theDruleFork [] c2holes goal176.1 goal176.2.1 goal176.2.2 hole176 =
      true := by
  decide +kernel

/-- Goal of hole 177 of the hub size 8 presentation. -/
def goal177 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr55 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr55
    (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 177 of the hub size 8 presentation. -/
def hole177 : Script :=
  .reducible

theorem hole177_ok :
    checkScript theRedpart theDruleFork [] c2holes goal177.1 goal177.2.1 goal177.2.2 hole177 =
      true := by
  decide +kernel

/-- Goal of hole 178 of the hub size 8 presentation. -/
def goal178 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 178 of the hub size 8 presentation. -/
def hole178 : Script :=
  (.hubcap (.one 4 0 (.one 7 4 (.two 0 2 7 (.two 1 3 4 (.two 5 6 5 .nil))))))

theorem hole178_ok :
    checkScript theRedpart theDruleFork [] c2holes goal178.1 goal178.2.1 goal178.2.2 hole178 =
      true := by
  decide +kernel

/-- Goal of hole 179 of the hub size 8 presentation. -/
def goal179 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 179 of the hub size 8 presentation. -/
def hole179 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 1 (.one 3 1 (.one 4 1 (.one 7
    4 (.two 5 6 5 .nil)))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2
    1 (.one 3 3 (.one 4 0 (.one 7 4 (.two 5 6 4 .nil)))))))) (.hubcap (.one 2 1 (.one 4 1 (.one 6 4
    (.one 7 4 (.two 0 5 6 (.two 1 3 4 .nil)))))))))

theorem hole179_ok :
    checkScript theRedpart theDruleFork [] c2holes goal179.1 goal179.2.1 goal179.2.2 hole179 =
      true := by
  decide +kernel

/-- Goal of hole 180 of the hub size 8 presentation. -/
def goal180 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 180 of the hub size 8 presentation. -/
def hole180 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 5 0 (.one 6 4 (.one 7 4 (.two 1 4 4 (.two 0 2 7
    (.two 0 3 6 (.two 2 3 4 .nil)))))))) (.split .hat 4 5 true false .reducible (.split .hat 1 5
    false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 3 (.one 5 0 (.one 6 4 (.one 7 4 (.two 3 4 3
    .nil)))))))) (.hubcap (.one 0 5 (.one 1 3 (.one 2 1 (.one 3 1 (.one 4 1 (.one 5 0 (.one 6 4
    (.one 7 4 .nil))))))))))))

theorem hole180_ok :
    checkScript theRedpart theDruleFork [] c2holes goal180.1 goal180.2.1 goal180.2.2 hole180 =
      true := by
  decide +kernel

/-- Goal of hole 181 of the hub size 8 presentation. -/
def goal181 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr55
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr55 (.cons .pr66 .pr69
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 181 of the hub size 8 presentation. -/
def hole181 : Script :=
  (.hubcap (.one 0 5 (.one 1 3 (.one 4 1 (.one 7 4 (.two 2 3 2 (.two 5 6 5 .nil)))))))

theorem hole181_ok :
    checkScript theRedpart theDruleFork [] c2holes goal181.1 goal181.2.1 goal181.2.2 hole181 =
      true := by
  decide +kernel

/-- Goal of hole 182 of the hub size 8 presentation. -/
def goal182 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr66 .pr69
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 182 of the hub size 8 presentation. -/
def hole182 : Script :=
  (.split .spoke 5 6 true false (.hubcap (.one 0 4 (.one 1 2 (.two 2 3 4 (.two 4 6 5 (.two 5 7 5
    .nil)))))) (.split .spoke 4 6 true false (.hubcap (.one 0 4 (.one 1 2 (.one 2 3 (.one 7 4 (.two
    3 4 3 (.two 5 6 4 .nil))))))) (.split .hat 2 6 true false (.hubcap (.one 0 4 (.one 1 2 (.one 3
    1 (.one 7 4 (.two 2 4 4 (.two 5 6 5 .nil))))))) (.split .hat 3 5 false false (.hubcap (.one 0 4
    (.one 1 2 (.one 2 2 (.one 3 1 (.one 4 2 (.one 7 4 (.two 5 6 5 .nil)))))))) (.split .hat 4 5
    false false (.hubcap (.one 0 4 (.one 1 2 (.one 4 1 (.one 7 4 (.two 2 3 4 (.two 5 6 5
    .nil))))))) (.split .fan1 3 6 true false .reducible (.split .hat 5 5 false false (.hubcap (.one
    0 4 (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 2 (.one 7 4 (.two 5 6 4 .nil)))))))) (.split .hat 6 5
    false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 2 (.one 3 2 (.one 6 4 (.one 7 4 (.two 4 5 2
    .nil)))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 2 (.one 5 2 (.one 6 3
    (.one 7 4 .nil)))))))))))))))))

theorem hole182_ok :
    checkScript theRedpart theDruleFork [] c2holes goal182.1 goal182.2.1 goal182.2.2 hole182 =
      true := by
  decide +kernel

/-- Goal of hole 183 of the hub size 8 presentation. -/
def goal183 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 183 of the hub size 8 presentation. -/
def hole183 : Script :=
  (.hubcap (.one 0 5 (.one 3 0 (.one 4 0 (.one 7 4 (.two 1 2 6 (.two 5 6 5 .nil)))))))

theorem hole183_ok :
    checkScript theRedpart theDruleFork [] c2holes goal183.1 goal183.2.1 goal183.2.2 hole183 =
      true := by
  decide +kernel

/-- Goal of hole 184 of the hub size 8 presentation. -/
def goal184 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 184 of the hub size 8 presentation. -/
def hole184 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 2 (.one 3 0 (.one 4 1 (.one 7
    4 (.two 5 6 5 .nil)))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2
    2 (.one 3 2 (.one 4 0 (.one 7 4 (.two 5 6 4 .nil)))))))) (.split .hat 5 5 true false .reducible
    (.split .hat 6 5 true false .reducible (.split .spoke 2 7 false false (.hubcap (.one 0 5 (.one
    1 3 (.one 2 0 (.one 4 1 (.two 3 6 5 (.two 5 7 6 .nil))))))) (.split .hat 1 5 false false
    (.hubcap (.one 0 4 (.one 1 2 (.one 2 2 (.one 4 1 (.two 3 6 5 (.two 5 7 6 .nil))))))) (.split
    .fan1 0 5 true false .reducible (.split .hat 4 6 false false (.hubcap (.one 0 5 (.one 1 3 (.one
    2 2 (.one 3 0 (.one 4 1 (.one 7 4 (.two 5 6 5 .nil)))))))) (.split .hat 5 6 false false
    (.hubcap (.one 0 5 (.one 1 3 (.one 2 2 (.one 4 0 (.two 3 6 5 (.two 5 7 5 .nil))))))) (.split
    .fan1 4 5 true false .reducible (.split .hat 7 6 false false (.hubcap (.one 0 5 (.one 1 3 (.one
    6 3 (.one 7 4 (.two 2 3 3 (.two 4 5 2 .nil))))))) (.split .hat 7 5 true false (.hubcap (.one 1
    3 (.one 3 1 (.one 6 4 (.one 7 4 (.two 0 2 6 (.two 4 5 2 .nil))))))) (.split .hat 0 5 true false
    .reducible (.hubcap (.one 0 5 (.one 1 3 (.one 6 3 (.one 7 3 (.two 2 3 3 (.two 4 5 3
    .nil))))))))))))))))))))

theorem hole184_ok :
    checkScript theRedpart theDruleFork [] c2holes goal184.1 goal184.2.1 goal184.2.2 hole184 =
      true := by
  decide +kernel

/-- Goal of hole 185 of the hub size 8 presentation. -/
def goal185 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 185 of the hub size 8 presentation. -/
def hole185 : Script :=
  (.hubcap (.one 0 5 (.one 1 3 (.one 2 0 (.one 7 4 (.two 3 4 3 (.two 5 6 5 .nil)))))))

theorem hole185_ok :
    checkScript theRedpart theDruleFork [] c2holes goal185.1 goal185.2.1 goal185.2.2 hole185 =
      true := by
  decide +kernel

/-- Goal of hole 186 of the hub size 8 presentation. -/
def goal186 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr77 .pr59
    (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 186 of the hub size 8 presentation. -/
def hole186 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 3 0 (.one 7 4 (.two 2 4 5 (.two 5 6 5 .nil)))))))

theorem hole186_ok :
    checkScript theRedpart theDruleFork [] c2holes goal186.1 goal186.2.1 goal186.2.2 hole186 =
      true := by
  decide +kernel

/-- Goal of hole 187 of the hub size 8 presentation. -/
def goal187 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr77 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 187 of the hub size 8 presentation. -/
def hole187 : Script :=
  (.split .spoke 5 6 true false (.hubcap (.one 0 4 (.one 1 2 (.one 2 4 (.one 3 0 (.one 4 1 (.one 7
    4 (.two 5 6 5 .nil)))))))) (.split .hat 2 5 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 3
    (.one 7 4 (.two 3 4 3 (.two 5 6 4 .nil))))))) (.split .fan1 2 5 true false .reducible (.split
    .hat 3 5 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 2 (.one 7 4 (.two
    5 6 4 .nil)))))))) (.split .hat 4 5 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 4 (.one 7
    4 (.two 3 4 2 (.two 5 6 4 .nil))))))) (.hubcap (.one 0 4 (.one 1 2 (.one 2 3 (.one 3 2 (.one 4
    1 (.one 7 4 (.two 5 6 4 .nil)))))))))))))

theorem hole187_ok :
    checkScript theRedpart theDruleFork [] c2holes goal187.1 goal187.2.1 goal187.2.2 hole187 =
      true := by
  decide +kernel

/-- Goal of hole 188 of the hub size 8 presentation. -/
def goal188 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr59
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 188 of the hub size 8 presentation. -/
def hole188 : Script :=
  (.split .hat 3 5 true false .reducible (.split .fan1 0 5 true false .reducible (.split .spoke 5 6
    true false (.hubcap (.one 0 5 (.one 1 3 (.one 2 2 (.one 3 0 (.two 4 6 5 (.two 5 7 5 .nil)))))))
    (.split .spoke 4 6 false false (.split .spoke 5 7 false false (.hubcap (.one 0 5 (.one 1 3
    (.one 2 2 (.one 3 0 (.one 4 2 (.one 5 0 (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 2 5
    false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 1 (.one 3 0 (.one 4 2 (.one 7 4 (.two 5 6 5
    .nil)))))))) (.hubcap (.one 1 3 (.one 2 2 (.one 3 0 (.one 7 4 (.two 0 6 8 (.two 4 5 3
    .nil))))))))) (.split .spoke 5 7 true false (.hubcap (.one 0 5 (.one 1 3 (.one 7 4 (.two 5 6 4
    (.two 2 3 3 (.two 2 4 3 (.two 3 4 3 .nil)))))))) (.split .hat 2 5 false false (.hubcap (.one 0
    5 (.one 1 3 (.one 2 1 (.one 5 0 (.one 6 4 (.one 7 4 (.two 3 4 3 .nil)))))))) (.hubcap (.one 1 3
    (.one 2 2 (.one 5 0 (.one 7 4 (.two 0 6 8 (.two 3 4 3 .nil)))))))))))))

theorem hole188_ok :
    checkScript theRedpart theDruleFork [] c2holes goal188.1 goal188.2.1 goal188.2.2 hole188 =
      true := by
  decide +kernel

/-- Goal of hole 189 of the hub size 8 presentation. -/
def goal189 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 189 of the hub size 8 presentation. -/
def hole189 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.one 3 2 (.one 6 4 (.one 7 4 (.two 4 5 5 .nil))))))))

theorem hole189_ok :
    checkScript theRedpart theDruleFork [] c2holes goal189.1 goal189.2.1 goal189.2.2 hole189 =
      true := by
  decide +kernel

/-- Goal of hole 190 of the hub size 8 presentation. -/
def goal190 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 190 of the hub size 8 presentation. -/
def hole190 : Script :=
  (.hubcap (.one 2 3 (.one 3 0 (.one 6 4 (.one 7 4 (.two 0 1 4 (.two 4 5 5 .nil)))))))

theorem hole190_ok :
    checkScript theRedpart theDruleFork [] c2holes goal190.1 goal190.2.1 goal190.2.2 hole190 =
      true := by
  decide +kernel

/-- Goal of hole 191 of the hub size 8 presentation. -/
def goal191 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 191 of the hub size 8 presentation. -/
def hole191 : Script :=
  (.hubcap (.one 4 0 (.one 5 3 (.one 6 4 (.one 7 4 (.two 0 1 4 (.two 2 3 5 .nil)))))))

theorem hole191_ok :
    checkScript theRedpart theDruleFork [] c2holes goal191.1 goal191.2.1 goal191.2.2 hole191 =
      true := by
  decide +kernel

/-- Goal of hole 192 of the hub size 8 presentation. -/
def goal192 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 192 of the hub size 8 presentation. -/
def hole192 : Script :=
  (.hubcap (.one 4 2 (.one 7 3 (.two 0 1 4 (.two 2 3 5 (.two 5 6 6 .nil))))))

theorem hole192_ok :
    checkScript theRedpart theDruleFork [] c2holes goal192.1 goal192.2.1 goal192.2.2 hole192 =
      true := by
  decide +kernel

/-- Goal of hole 193 of the hub size 8 presentation. -/
def goal193 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 193 of the hub size 8 presentation. -/
def hole193 : Script :=
  (.hubcap (.one 0 2 (.one 1 3 (.one 2 4 (.one 5 0 (.one 6 3 (.one 7 3 (.two 3 4 5 .nil))))))))

theorem hole193_ok :
    checkScript theRedpart theDruleFork [] c2holes goal193.1 goal193.2.1 goal193.2.2 hole193 =
      true := by
  decide +kernel

/-- Goal of hole 194 of the hub size 8 presentation. -/
def goal194 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 194 of the hub size 8 presentation. -/
def hole194 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 6 3 (.one 7 3 (.two 2 3 5 (.two 4 5 5 .nil)))))))

theorem hole194_ok :
    checkScript theRedpart theDruleFork [] c2holes goal194.1 goal194.2.1 goal194.2.2 hole194 =
      true := by
  decide +kernel

/-- Goal of hole 195 of the hub size 8 presentation. -/
def goal195 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 195 of the hub size 8 presentation. -/
def hole195 : Script :=
  (.hubcap (.one 0 1 (.one 1 3 (.one 2 3 (.one 4 0 (.one 6 3 (.one 7 3 (.two 3 5 7 .nil))))))))

theorem hole195_ok :
    checkScript theRedpart theDruleFork [] c2holes goal195.1 goal195.2.1 goal195.2.2 hole195 =
      true := by
  decide +kernel

/-- Goal of hole 196 of the hub size 8 presentation. -/
def goal196 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr79
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr79 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 196 of the hub size 8 presentation. -/
def hole196 : Script :=
  (.hubcap (.one 0 0 (.one 1 3 (.one 6 3 (.one 7 3 (.two 2 3 6 (.two 4 5 5 .nil)))))))

theorem hole196_ok :
    checkScript theRedpart theDruleFork [] c2holes goal196.1 goal196.2.1 goal196.2.2 hole196 =
      true := by
  decide +kernel

/-- Goal of hole 197 of the hub size 8 presentation. -/
def goal197 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr56 (.cons .pr66 .pr69
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 197 of the hub size 8 presentation. -/
def hole197 : Script :=
  (.hubcap (.one 0 1 (.one 1 2 (.one 2 3 (.one 3 3 (.one 6 3 (.one 7 3 (.two 4 5 5 .nil))))))))

theorem hole197_ok :
    checkScript theRedpart theDruleFork [] c2holes goal197.1 goal197.2.1 goal197.2.2 hole197 =
      true := by
  decide +kernel

/-- Goal of hole 198 of the hub size 8 presentation. -/
def goal198 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr56
    (.cons6 .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr56 (.cons6 .pr55 .pr55
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 198 of the hub size 8 presentation. -/
def hole198 : Script :=
  .reducible

theorem hole198_ok :
    checkScript theRedpart theDruleFork [] c2holes goal198.1 goal198.2.1 goal198.2.2 hole198 =
      true := by
  decide +kernel

/-- Goal of hole 199 of the hub size 8 presentation. -/
def goal199 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr56 (.cons6 .pr55 .pr69
    (.cons .pr66 .pr79 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 199 of the hub size 8 presentation. -/
def hole199 : Script :=
  (.hubcap (.one 0 1 (.one 1 3 (.one 2 3 (.one 3 2 (.one 6 3 (.one 7 3 (.two 4 5 5 .nil))))))))

theorem hole199_ok :
    checkScript theRedpart theDruleFork [] c2holes goal199.1 goal199.2.1 goal199.2.2 hole199 =
      true := by
  decide +kernel

/-- Goal of hole 200 of the hub size 8 presentation. -/
def goal200 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr79 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr56 (.cons6 .pr55 .pr69
    (.cons .pr66 .pr56 (.cons .pr66 .pr79 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 200 of the hub size 8 presentation. -/
def hole200 : Script :=
  (.hubcap (.one 0 1 (.one 1 3 (.one 2 4 (.one 3 2 (.one 4 0 (.one 5 4 (.one 6 3 (.one 7 3
    .nil)))))))))

theorem hole200_ok :
    checkScript theRedpart theDruleFork [] c2holes goal200.1 goal200.2.1 goal200.2.2 hole200 =
      true := by
  decide +kernel

/-- Goal of hole 201 of the hub size 8 presentation. -/
def goal201 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr56 (.cons6 .pr55 .pr69
    (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 201 of the hub size 8 presentation. -/
def hole201 : Script :=
  (.split .hat 7 6 true false (.hubcap (.one 0 0 (.one 1 3 (.one 2 4 (.one 5 2 (.one 6 3 (.one 7 3
    (.two 3 4 5 .nil)))))))) (.split .hat 1 5 false false (.split .spoke 0 8 false false (.hubcap
    (.one 0 0 (.one 1 3 (.one 6 3 (.one 7 3 (.two 2 3 6 (.two 4 5 5 .nil))))))) (.split .hat 4 5
    false false (.hubcap (.one 0 1 (.one 1 3 (.one 6 3 (.one 7 3 (.two 2 3 5 (.two 4 5 5
    .nil))))))) (.split .hat 3 5 true false (.hubcap (.one 0 1 (.one 1 3 (.one 2 3 (.one 3 3 (.one
    4 1 (.one 5 3 (.one 6 3 (.one 7 3 .nil))))))))) (.split .hat 5 6 false false (.hubcap (.one 0 1
    (.one 1 3 (.one 4 2 (.one 5 2 (.one 6 3 (.one 7 3 (.two 2 3 6 .nil)))))))) (.split .hat 5 5
    true false (.hubcap (.one 0 1 (.one 1 3 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 3 (.two 2 3 5
    .nil)))))))) (.split .hat 6 5 false false (.hubcap (.one 0 1 (.one 1 3 (.one 2 4 (.one 5 1
    (.one 6 3 (.one 7 3 (.two 3 4 5 .nil)))))))) (.split .hat 0 5 false false (.hubcap (.one 0 0
    (.one 1 3 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 3 (.two 2 3 6 .nil)))))))) (.split .fan1 0 5
    true false (.hubcap (.one 0 0 (.one 1 3 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 3 (.two 2 3 6
    .nil)))))))) (.split .fan1 2 6 false false (.hubcap (.one 0 1 (.one 1 3 (.one 2 4 (.one 5 3
    (.one 6 3 (.one 7 3 (.two 3 4 3 .nil)))))))) (.hubcap (.one 0 1 (.one 1 3 (.one 2 2 (.one 3 4
    (.one 4 1 (.one 5 3 (.one 6 3 (.one 7 3 .nil)))))))))))))))))) (.split .fan1 3 5 true false
    .reducible (.split .spoke 0 8 false false (.hubcap (.one 0 0 (.one 1 3 (.one 6 3 (.one 7 3
    (.two 2 3 7 (.two 4 5 4 .nil))))))) (.split .fan3 0 5 true false .reducible (.split .hat 4 5
    false false (.hubcap (.one 0 1 (.one 1 3 (.one 6 3 (.one 7 3 (.two 2 3 6 (.two 4 5 4
    .nil))))))) (.split .fan1 3 6 true false .reducible (.split .hat 3 5 false false (.hubcap (.one
    0 1 (.one 1 3 (.one 2 3 (.one 4 1 (.one 6 3 (.one 7 3 (.two 3 5 6 .nil)))))))) (.hubcap (.one 0
    1 (.one 1 3 (.one 2 4 (.one 4 1 (.one 6 3 (.one 7 3 (.two 3 5 5 .nil))))))))))))))))

theorem hole201_ok :
    checkScript theRedpart theDruleFork [] c2holes goal201.1 goal201.2.1 goal201.2.2 hole201 =
      true := by
  decide +kernel

/-- Goal of hole 202 of the hub size 8 presentation. -/
def goal202 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 202 of the hub size 8 presentation. -/
def hole202 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 6 4 (.one 7 3 (.two 2 3 4 (.two 4 5 5 .nil)))))))

theorem hole202_ok :
    checkScript theRedpart theDruleFork [] c2holes goal202.1 goal202.2.1 goal202.2.2 hole202 =
      true := by
  decide +kernel

/-- Goal of hole 203 of the hub size 8 presentation. -/
def goal203 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 203 of the hub size 8 presentation. -/
def hole203 : Script :=
  (.hubcap (.one 0 1 (.one 1 2 (.one 6 4 (.one 7 3 (.two 2 3 5 (.two 4 5 5 .nil)))))))

theorem hole203_ok :
    checkScript theRedpart theDruleFork [] c2holes goal203.1 goal203.2.1 goal203.2.2 hole203 =
      true := by
  decide +kernel

/-- Goal of hole 204 of the hub size 8 presentation. -/
def goal204 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr55
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 204 of the hub size 8 presentation. -/
def hole204 : Script :=
  (.split .fan1 2 5 true false .reducible (.split .hat 3 6 false false (.hubcap (.one 0 1 (.one 1 3
    (.one 2 3 (.one 7 3 (.two 3 6 5 (.two 4 5 5 .nil))))))) (.split .hat 3 5 true false (.hubcap
    (.one 0 1 (.one 1 3 (.one 2 4 (.one 7 3 (.two 3 6 5 (.two 4 5 4 .nil))))))) (.split .hat 1 6
    false false (.hubcap (.one 0 0 (.one 1 3 (.one 7 3 (.two 4 5 5 (.two 2 3 6 (.two 2 6 6 (.two 3
    6 7 .nil)))))))) (.split .hat 4 5 true false (.hubcap (.one 0 1 (.one 1 3 (.one 7 3 (.two 4 5 4
    (.two 2 3 6 (.two 2 6 6 (.two 3 6 7 .nil)))))))) (.split .spoke 3 6 false false (.hubcap (.one
    0 1 (.one 1 3 (.one 6 4 (.one 7 3 (.two 2 3 4 (.two 4 5 5 .nil))))))) (.hubcap (.one 0 1 (.one
    1 3 (.one 2 3 (.one 4 2 (.one 6 4 (.one 7 3 (.two 3 5 4 .nil))))))))))))))

theorem hole204_ok :
    checkScript theRedpart theDruleFork [] c2holes goal204.1 goal204.2.1 goal204.2.2 hole204 =
      true := by
  decide +kernel

/-- Goal of hole 205 of the hub size 8 presentation. -/
def goal205 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 205 of the hub size 8 presentation. -/
def hole205 : Script :=
  .reducible

theorem hole205_ok :
    checkScript theRedpart theDruleFork [] c2holes goal205.1 goal205.2.1 goal205.2.2 hole205 =
      true := by
  decide +kernel

/-- Goal of hole 206 of the hub size 8 presentation. -/
def goal206 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr55 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr55 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 206 of the hub size 8 presentation. -/
def hole206 : Script :=
  .reducible

theorem hole206_ok :
    checkScript theRedpart theDruleFork [] c2holes goal206.1 goal206.2.1 goal206.2.2 hole206 =
      true := by
  decide +kernel

/-- Goal of hole 207 of the hub size 8 presentation. -/
def goal207 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 207 of the hub size 8 presentation. -/
def hole207 : Script :=
  (.hubcap (.one 2 4 (.one 5 0 (.one 6 4 (.one 7 4 (.two 0 1 3 (.two 3 4 5 .nil)))))))

theorem hole207_ok :
    checkScript theRedpart theDruleFork [] c2holes goal207.1 goal207.2.1 goal207.2.2 hole207 =
      true := by
  decide +kernel

/-- Goal of hole 208 of the hub size 8 presentation. -/
def goal208 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr69 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 208 of the hub size 8 presentation. -/
def hole208 : Script :=
  (.hubcap (.one 0 1 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 5 (.two 4 5 4 .nil)))))))

theorem hole208_ok :
    checkScript theRedpart theDruleFork [] c2holes goal208.1 goal208.2.1 goal208.2.2 hole208 =
      true := by
  decide +kernel

/-- Goal of hole 209 of the hub size 8 presentation. -/
def goal209 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr69 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 209 of the hub size 8 presentation. -/
def hole209 : Script :=
  (.hubcap (.one 2 3 (.one 4 0 (.one 6 4 (.one 7 4 (.two 0 1 3 (.two 3 5 6 .nil)))))))

theorem hole209_ok :
    checkScript theRedpart theDruleFork [] c2holes goal209.1 goal209.2.1 goal209.2.2 hole209 =
      true := by
  decide +kernel

/-- The goals of the holes of part 5. -/
def part5Holes : List ScriptGoal :=
  [goal166, goal167, goal168, goal169, goal170, goal171, goal172, goal173, goal174, goal175,
    goal176, goal177, goal178, goal179, goal180, goal181, goal182, goal183, goal184, goal185,
    goal186, goal187, goal188, goal189, goal190, goal191, goal192, goal193, goal194, goal195,
    goal196, goal197, goal198, goal199, goal200, goal201, goal202, goal203, goal204, goal205,
    goal206, goal207, goal208, goal209]

theorem part5Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part5Holes, g.Holds := by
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
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole195_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole196_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole197_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole198_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole199_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole200_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole201_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole202_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole203_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole204_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole205_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole206_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole207_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole208_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole209_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
