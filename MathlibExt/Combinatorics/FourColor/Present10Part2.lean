/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present10.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present10Cuts

/-!
# Presentation for hub size 10, part 2

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present10.v`): subtrees of the presentation script for hub size 10, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present10

/-- Goal of hole 31 of the hub size 10 presentation. -/
def goal31 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 31 of the hub size 10 presentation. -/
def hole31 : Script :=
  (.split .spoke 2 5 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 3 (.one 4 5 (.one 5
    4 (.one 6 4 (.one 7 4 (.two 8 9 7 .nil)))))))))) (.split .spoke 4 6 true false .reducible
    (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 4 (.one 4 2 (.one 5 4 (.one 6 4 (.one 7 4 (.one
    8 4 (.one 9 4 .nil)))))))))))))

theorem hole31_ok :
    checkScript theRedpart theDruleFork [] c2holes goal31.1 goal31.2.1 goal31.2.2 hole31 =
      true := by
  decide +kernel

/-- Goal of hole 32 of the hub size 10 presentation. -/
def goal32 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 32 of the hub size 10 presentation. -/
def hole32 : Script :=
  (.similar 0 3 true)

theorem hole32_ok :
    checkScript theRedpart theDruleFork [] c2holes goal32.1 goal32.2.1 goal32.2.2 hole32 =
      true := by
  decide +kernel

/-- Goal of hole 33 of the hub size 10 presentation. -/
def goal33 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 33 of the hub size 10 presentation. -/
def hole33 : Script :=
  .reducible

theorem hole33_ok :
    checkScript theRedpart theDruleFork [] c2holes goal33.1 goal33.2.1 goal33.2.2 hole33 =
      true := by
  decide +kernel

/-- Goal of hole 34 of the hub size 10 presentation. -/
def goal34 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 34 of the hub size 10 presentation. -/
def hole34 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 1 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.one 8
    4 (.one 9 4 .nil)))))))))))

theorem hole34_ok :
    checkScript theRedpart theDruleFork [] c2holes goal34.1 goal34.2.1 goal34.2.2 hole34 =
      true := by
  decide +kernel

/-- Goal of hole 35 of the hub size 10 presentation. -/
def goal35 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 35 of the hub size 10 presentation. -/
def hole35 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8
    9 5 .nil))))))))))

theorem hole35_ok :
    checkScript theRedpart theDruleFork [] c2holes goal35.1 goal35.2.1 goal35.2.2 hole35 =
      true := by
  decide +kernel

/-- Goal of hole 36 of the hub size 10 presentation. -/
def goal36 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 36 of the hub size 10 presentation. -/
def hole36 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 3 (.two 8
    9 6 .nil))))))))))

theorem hole36_ok :
    checkScript theRedpart theDruleFork [] c2holes goal36.1 goal36.2.1 goal36.2.2 hole36 =
      true := by
  decide +kernel

/-- Goal of hole 37 of the hub size 10 presentation. -/
def goal37 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 .nil)))))))))))

/-- Hole 37 of the hub size 10 presentation. -/
def hole37 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8
    9 5 .nil))))))))))

theorem hole37_ok :
    checkScript theRedpart theDruleFork [] c2holes goal37.1 goal37.2.1 goal37.2.2 hole37 =
      true := by
  decide +kernel

/-- Goal of hole 38 of the hub size 10 presentation. -/
def goal38 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr79 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr79 (.cons .pr66 .pr59 .nil)))))))))))

/-- Hole 38 of the hub size 10 presentation. -/
def hole38 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 3 (.one 8
    2 (.one 9 4 .nil)))))))))))

theorem hole38_ok :
    checkScript theRedpart theDruleFork [] c2holes goal38.1 goal38.2.1 goal38.2.2 hole38 =
      true := by
  decide +kernel

/-- Goal of hole 39 of the hub size 10 presentation. -/
def goal39 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr79 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr79 .nil)))))))))))

/-- Hole 39 of the hub size 10 presentation. -/
def hole39 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.one 8
    2 (.one 9 3 .nil)))))))))))

theorem hole39_ok :
    checkScript theRedpart theDruleFork [] c2holes goal39.1 goal39.2.1 goal39.2.2 hole39 =
      true := by
  decide +kernel

/-- Goal of hole 40 of the hub size 10 presentation. -/
def goal40 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr59 .pr55 (.cons .pr66 .pr56 (.cons .pr66 .pr56 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr66 .pr56 (.cons .pr66 .pr56 .nil)))))))))))

/-- Hole 40 of the hub size 10 presentation. -/
def hole40 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 2 (.two 8
    9 7 .nil))))))))))

theorem hole40_ok :
    checkScript theRedpart theDruleFork [] c2holes goal40.1 goal40.2.1 goal40.2.2 hole40 =
      true := by
  decide +kernel

/-- Goal of hole 41 of the hub size 10 presentation. -/
def goal41 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr66 .pr56 (.cons .pr66 .pr56 .nil)))))))))))

/-- Part of a presentation script. -/
def hole41_0 : Script :=
  (.split .hat 0 6 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5
    (.one 6 4 (.one 9 3 (.two 7 8 6 .nil)))))))))) (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5
    (.one 4 4 (.one 5 5 (.one 6 4 (.one 9 4 (.two 7 8 5 .nil)))))))))))

/-- Hole 41 of the hub size 10 presentation. -/
def hole41 : Script :=
  (.split .hat 7 6 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5
    (.one 6 4 (.one 7 3 (.two 8 9 6 .nil)))))))))) (.split .hat 6 5 false true (.split .spoke 3 6
    false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4
    (.one 9 4 (.two 7 8 6 .nil)))))))))) (.split .hat 2 5 true false (.hubcap (.one 0 4 (.one 1 5
    (.one 2 4 (.one 4 4 (.one 6 4 (.one 7 4 (.two 3 5 9 (.two 8 9 6 .nil))))))))) (.split .hat 1 5
    false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4
    (.one 7 4 (.two 8 9 6 .nil)))))))))) (.split .hat 2 6 true false .reducible (.split .hat 0 5
    true false .reducible (.split .hat 3 5 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 3 (.one
    3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8 9 7 .nil)))))))))) (.split .fan1 3 5 true
    false .reducible (.split .hat 4 6 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 3
    (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8 9 7 .nil)))))))))) (.split .hat 4 5 true false
    (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.two
    8 9 7 .nil)))))))))) (.split .fan1 3 6 true false .reducible (.split .hat 5 5 false false
    (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 4 (.one
    8 4 (.one 9 4 .nil))))))))))) (.split .hat 6 6 true false .reducible (.split .hat 7 5 false
    false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 3 (.one 7 3
    (.one 8 3 (.one 9 4 .nil))))))))))) (.split .hat 8 5 true false (.hubcap (.one 0 4 (.one 1 5
    (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.two 7 8 6 (.two 7 9 7 (.two 8 9 6
    .nil))))))))))) (.split .hat 9 5 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5
    (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 3 (.one 8 3 (.one 9 3 .nil)))))))))))
    hole41_0))))))))))))))) (.split .hat 1 5 false false (.similar 0 3 true) (.split .hat 2 6 true
    false .reducible (.split .hat 5 6 true false .reducible (.split .hat 7 5 true false .reducible
    (.split .hat 0 5 true false .reducible (.split .fan1 8 5 true false .reducible (.hubcap (.one 0
    4 (.one 1 5 (.one 2 4 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8 9 6
    .nil))))))))))))))))))

theorem hole41_ok :
    checkScript theRedpart theDruleFork [] c2holes goal41.1 goal41.2.1 goal41.2.2 hole41 =
      true := by
  decide +kernel

/-- Goal of hole 42 of the hub size 10 presentation. -/
def goal42 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 42 of the hub size 10 presentation. -/
def hole42 : Script :=
  (.similar 0 1 false)

theorem hole42_ok :
    checkScript theRedpart theDruleFork [] c2holes goal42.1 goal42.2.1 goal42.2.2 hole42 =
      true := by
  decide +kernel

/-- Goal of hole 43 of the hub size 10 presentation. -/
def goal43 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 43 of the hub size 10 presentation. -/
def hole43 : Script :=
  (.similar 0 6 false)

theorem hole43_ok :
    checkScript theRedpart theDruleFork [] c2holes goal43.1 goal43.2.1 goal43.2.2 hole43 =
      true := by
  decide +kernel

/-- Goal of hole 44 of the hub size 10 presentation. -/
def goal44 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 44 of the hub size 10 presentation. -/
def hole44 : Script :=
  (.similar 0 7 false)

theorem hole44_ok :
    checkScript theRedpart theDruleFork [] c2holes goal44.1 goal44.2.1 goal44.2.2 hole44 =
      true := by
  decide +kernel

/-- Goal of hole 45 of the hub size 10 presentation. -/
def goal45 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 45 of the hub size 10 presentation. -/
def hole45 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 4 (.one 6 4 (.one 7 4 (.two 4 5 8 (.two 8 9 8
    .nil)))))))))

theorem hole45_ok :
    checkScript theRedpart theDruleFork [] c2holes goal45.1 goal45.2.1 goal45.2.2 hole45 =
      true := by
  decide +kernel

/-- Goal of hole 46 of the hub size 10 presentation. -/
def goal46 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 46 of the hub size 10 presentation. -/
def hole46 : Script :=
  (.hubcapCut (.one 0 4 (.one 1 4 (.one 6 4 (.one 7 4 (.two 2 5 9 (.two 3 4 7 (.two 8 9 8
    .nil))))))) [.leaf, .leaf, .leaf, .leaf, (.node (.hole 24) (.node (.hole 25) (.node (.hole 26)
    (.node (.hole 27) (.node (.hole 28) (.node (.hole 29) (.node (.hole 30) (.node (.hole 31)
    (.node (.hole 32) (.node (.hole 33) (.node (.hole 34) (.node (.hole 35) (.node (.hole 36)
    (.node (.hole 37) (.node (.hole 38) (.node (.hole 39) (.node (.hole 40) (.node (.hole 41)
    (.node (.hole 42) (.node (.hole 43) (.node (.hole 44) (.hole 45)))))))))))))))))))))), .leaf,
    .leaf])

theorem hole46_ok :
    checkScript theRedpart theDruleFork [] c2holes goal46.1 goal46.2.1 goal46.2.2 hole46 =
      true := by
  decide +kernel

/-- Goal of hole 47 of the hub size 10 presentation. -/
def goal47 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 47 of the hub size 10 presentation. -/
def hole47 : Script :=
  (.split .spoke 1 5 false false (.similar 0 6 true) (.hubcap (.one 0 4 (.one 1 5 (.one 2 5 (.one 3
    4 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.two 8 9 6 .nil)))))))))))

theorem hole47_ok :
    checkScript theRedpart theDruleFork [] c2holes goal47.1 goal47.2.1 goal47.2.2 hole47 =
      true := by
  decide +kernel

/-- Goal of hole 48 of the hub size 10 presentation. -/
def goal48 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 48 of the hub size 10 presentation. -/
def hole48 : Script :=
  (.similar 0 4 false)

theorem hole48_ok :
    checkScript theRedpart theDruleFork [] c2holes goal48.1 goal48.2.1 goal48.2.2 hole48 =
      true := by
  decide +kernel

/-- Goal of hole 49 of the hub size 10 presentation. -/
def goal49 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 49 of the hub size 10 presentation. -/
def hole49 : Script :=
  (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.one 8
    5 (.one 9 4 .nil)))))))))))

theorem hole49_ok :
    checkScript theRedpart theDruleFork [] c2holes goal49.1 goal49.2.1 goal49.2.2 hole49 =
      true := by
  decide +kernel

/-- Goal of hole 50 of the hub size 10 presentation. -/
def goal50 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 50 of the hub size 10 presentation. -/
def hole50 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 1 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.one 8
    5 (.one 9 5 .nil)))))))))))

theorem hole50_ok :
    checkScript theRedpart theDruleFork [] c2holes goal50.1 goal50.2.1 goal50.2.2 hole50 =
      true := by
  decide +kernel

/-- Goal of hole 51 of the hub size 10 presentation. -/
def goal51 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 51 of the hub size 10 presentation. -/
def hole51 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 5 1 (.one 6 4 (.one 7 4 (.one 8
    5 (.one 9 5 .nil)))))))))))

theorem hole51_ok :
    checkScript theRedpart theDruleFork [] c2holes goal51.1 goal51.2.1 goal51.2.2 hole51 =
      true := by
  decide +kernel

/-- Goal of hole 52 of the hub size 10 presentation. -/
def goal52 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 52 of the hub size 10 presentation. -/
def hole52 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 5 3 (.one 6 4 (.one 7 3 (.one 8
    4 (.one 9 5 .nil)))))))))))

theorem hole52_ok :
    checkScript theRedpart theDruleFork [] c2holes goal52.1 goal52.2.1 goal52.2.2 hole52 =
      true := by
  decide +kernel

/-- Goal of hole 53 of the hub size 10 presentation. -/
def goal53 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 53 of the hub size 10 presentation. -/
def hole53 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8
    9 6 .nil))))))))))

theorem hole53_ok :
    checkScript theRedpart theDruleFork [] c2holes goal53.1 goal53.2.1 goal53.2.2 hole53 =
      true := by
  decide +kernel

/-- Goal of hole 54 of the hub size 10 presentation. -/
def goal54 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr79 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 .nil)))))))))))

/-- Hole 54 of the hub size 10 presentation. -/
def hole54 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8
    9 6 .nil))))))))))

theorem hole54_ok :
    checkScript theRedpart theDruleFork [] c2holes goal54.1 goal54.2.1 goal54.2.2 hole54 =
      true := by
  decide +kernel

/-- Goal of hole 55 of the hub size 10 presentation. -/
def goal55 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr79 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr79 (.cons .pr66 .pr59 .nil)))))))))))

/-- Hole 55 of the hub size 10 presentation. -/
def hole55 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8
    9 6 .nil))))))))))

theorem hole55_ok :
    checkScript theRedpart theDruleFork [] c2holes goal55.1 goal55.2.1 goal55.2.2 hole55 =
      true := by
  decide +kernel

/-- Goal of hole 56 of the hub size 10 presentation. -/
def goal56 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr56 .pr55 (.cons .pr66 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr56 .pr55 (.cons .pr66 .pr59 .nil)))))))))))

/-- Hole 56 of the hub size 10 presentation. -/
def hole56 : Script :=
  .reducible

theorem hole56_ok :
    checkScript theRedpart theDruleFork [] c2holes goal56.1 goal56.2.1 goal56.2.2 hole56 =
      true := by
  decide +kernel

/-- Goal of hole 57 of the hub size 10 presentation. -/
def goal57 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr79 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr56 .pr69 (.cons .pr66 .pr79 .nil)))))))))))

/-- Hole 57 of the hub size 10 presentation. -/
def hole57 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.one 8
    3 (.one 9 3 .nil)))))))))))

theorem hole57_ok :
    checkScript theRedpart theDruleFork [] c2holes goal57.1 goal57.2.1 goal57.2.2 hole57 =
      true := by
  decide +kernel

/-- Goal of hole 58 of the hub size 10 presentation. -/
def goal58 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr79 (.cons .pr56 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr56 .pr69 (.cons .pr66 .pr56 .nil)))))))))))

/-- Hole 58 of the hub size 10 presentation. -/
def hole58 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8
    9 6 .nil))))))))))

theorem hole58_ok :
    checkScript theRedpart theDruleFork [] c2holes goal58.1 goal58.2.1 goal58.2.2 hole58 =
      true := by
  decide +kernel

/-- Goal of hole 59 of the hub size 10 presentation. -/
def goal59 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr56 (.cons .pr56 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr56 .pr69 (.cons .pr66 .pr56 .nil)))))))))))

/-- Hole 59 of the hub size 10 presentation. -/
def hole59 : Script :=
  (.split .fan1 9 5 true false .reducible (.split .hat 3 5 true true (.split .hat 4 6 true false
    .reducible (.split .spoke 1 5 false false (.hubcap (.one 0 4 (.one 3 4 (.one 4 4 (.one 5 5
    (.one 6 4 (.one 7 4 (.two 1 2 7 (.two 8 9 8 .nil))))))))) (.split .spoke 2 6 false false
    (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 3 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two
    8 9 8 .nil)))))))))) (.split .fan1 2 5 true false .reducible (.split .spoke 5 6 false false
    (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 4 (.two
    8 9 8 .nil)))))))))) (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 7 4 (.two
    5 6 7 (.two 8 9 8 .nil)))))))))))))) (.split .hat 5 5 true false (.similar 0 2 true) (.split
    .spoke 2 6 false false (.hubcap (.one 0 4 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4
    (.two 1 2 7 (.two 8 9 8 .nil))))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 4 (.one 1
    4 (.one 2 5 (.one 3 4 (.one 4 4 (.one 7 4 (.two 5 6 7 (.two 8 9 8 .nil))))))))) (.split .spoke
    1 5 false true (.split .spoke 6 5 false false (.similar 1 7 false) (.split .hat 6 5 true false
    (.similar 0 3 false) (.split .hat 8 5 true false (.similar 0 9 true) (.split .hat 1 5 false
    false (.hubcap (.one 0 3 (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4
    (.one 8 5 (.one 9 3 .nil))))))))))) (.split .fan1 1 5 true false .reducible (.split .hat 2 6
    false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4
    (.one 7 4 (.one 8 5 (.one 9 4 .nil))))))))))) (.split .hat 3 6 false false (.hubcap (.one 0 4
    (.one 1 4 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8 9 8
    .nil)))))))))) (.split .fan1 2 5 true false .reducible (.split .hat 4 5 false false (.hubcap
    (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 3 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 4 (.one 8 5 (.one
    9 4 .nil))))))))))) (.hubcap (.one 0 4 (.one 3 4 (.one 4 4 (.one 7 4 (.two 1 2 8 (.two 5 6 8
    (.two 8 9 8 .nil))))))))))))))))) (.split .spoke 6 5 false false (.similar 0 7 false)
    .reducible)))))))

theorem hole59_ok :
    checkScript theRedpart theDruleFork [] c2holes goal59.1 goal59.2.1 goal59.2.2 hole59 =
      true := by
  decide +kernel

/-- Goal of hole 60 of the hub size 10 presentation. -/
def goal60 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 60 of the hub size 10 presentation. -/
def hole60 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.one 8
    5 (.one 9 4 .nil)))))))))))

theorem hole60_ok :
    checkScript theRedpart theDruleFork [] c2holes goal60.1 goal60.2.1 goal60.2.2 hole60 =
      true := by
  decide +kernel

/-- Goal of hole 61 of the hub size 10 presentation. -/
def goal61 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 61 of the hub size 10 presentation. -/
def hole61 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8
    9 8 .nil))))))))))

theorem hole61_ok :
    checkScript theRedpart theDruleFork [] c2holes goal61.1 goal61.2.1 goal61.2.2 hole61 =
      true := by
  decide +kernel

/-- Goal of hole 62 of the hub size 10 presentation. -/
def goal62 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 62 of the hub size 10 presentation. -/
def hole62 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 2 (.one 6 4 (.one 7 4 (.two 8
    9 8 .nil))))))))))

theorem hole62_ok :
    checkScript theRedpart theDruleFork [] c2holes goal62.1 goal62.2.1 goal62.2.2 hole62 =
      true := by
  decide +kernel

/-- Goal of hole 63 of the hub size 10 presentation. -/
def goal63 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 63 of the hub size 10 presentation. -/
def hole63 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 3 (.one 6 4 (.one 7 3 (.one 8
    4 (.one 9 4 .nil)))))))))))

theorem hole63_ok :
    checkScript theRedpart theDruleFork [] c2holes goal63.1 goal63.2.1 goal63.2.2 hole63 =
      true := by
  decide +kernel

/-- Goal of hole 64 of the hub size 10 presentation. -/
def goal64 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 64 of the hub size 10 presentation. -/
def hole64 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.one 8
    0 (.one 9 3 .nil)))))))))))

theorem hole64_ok :
    checkScript theRedpart theDruleFork [] c2holes goal64.1 goal64.2.1 goal64.2.2 hole64 =
      true := by
  decide +kernel

/-- Goal of hole 65 of the hub size 10 presentation. -/
def goal65 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr79 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr79 .pr59 .nil)))))))))))

/-- Hole 65 of the hub size 10 presentation. -/
def hole65 : Script :=
  (.hubcap (.one 0 3 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8
    9 6 .nil))))))))))

theorem hole65_ok :
    checkScript theRedpart theDruleFork [] c2holes goal65.1 goal65.2.1 goal65.2.2 hole65 =
      true := by
  decide +kernel

/-- Goal of hole 66 of the hub size 10 presentation. -/
def goal66 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr59 .nil)))))))))))

/-- Hole 66 of the hub size 10 presentation. -/
def hole66 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5
    5 (.one 6 4 (.one 7 4 (.one 8 4 (.one 9 3 .nil))))))))))) (.split .spoke 3 5 false false
    (.hubcap (.one 0 4 (.one 1 5 (.one 3 5 (.one 5 5 (.one 6 4 (.one 7 4 (.two 2 4 7 (.two 8 9 6
    .nil))))))))) (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 7 4 (.two 5 6 8
    (.two 8 9 6 .nil)))))))))))

theorem hole66_ok :
    checkScript theRedpart theDruleFork [] c2holes goal66.1 goal66.2.1 goal66.2.2 hole66 =
      true := by
  decide +kernel

/-- Goal of hole 67 of the hub size 10 presentation. -/
def goal67 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil)))))))))))

/-- Hole 67 of the hub size 10 presentation. -/
def hole67 : Script :=
  (.hubcap (.one 3 5 (.one 5 4 (.one 6 4 (.one 7 4 (.two 0 2 7 (.two 1 4 8 (.two 8 9 8 .nil))))))))

theorem hole67_ok :
    checkScript theRedpart theDruleFork [] c2holes goal67.1 goal67.2.1 goal67.2.2 hole67 =
      true := by
  decide +kernel

/-- Goal of hole 68 of the hub size 10 presentation. -/
def goal68 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr69
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil)))))))))))

/-- Hole 68 of the hub size 10 presentation. -/
def hole68 : Script :=
  (.hubcap (.one 0 3 (.one 1 4 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8
    9 7 .nil))))))))))

theorem hole68_ok :
    checkScript theRedpart theDruleFork [] c2holes goal68.1 goal68.2.1 goal68.2.2 hole68 =
      true := by
  decide +kernel

/-- Goal of hole 69 of the hub size 10 presentation. -/
def goal69 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr55
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr79 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil)))))))))))

/-- Hole 69 of the hub size 10 presentation. -/
def hole69 : Script :=
  (.hubcap (.one 3 5 (.one 5 4 (.one 6 4 (.one 7 4 (.two 0 2 7 (.two 1 4 8 (.two 8 9 8 .nil))))))))

theorem hole69_ok :
    checkScript theRedpart theDruleFork [] c2holes goal69.1 goal69.2.1 goal69.2.2 hole69 =
      true := by
  decide +kernel

/-- Goal of hole 70 of the hub size 10 presentation. -/
def goal70 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr55
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr56 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil)))))))))))

/-- Hole 70 of the hub size 10 presentation. -/
def hole70 : Script :=
  (.split .fan1 5 5 true false .reducible (.split .hat 8 6 false false (.hubcap (.one 1 5 (.one 3 5
    (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 0 2 7 (.two 8 9 6 .nil))))))))) (.split .fan1 8 5
    true false .reducible (.split .hat 9 6 false false (.hubcap (.one 1 5 (.one 3 5 (.one 4 4 (.one
    5 5 (.one 6 4 (.one 7 4 (.one 8 3 (.one 9 3 (.two 0 2 7 .nil)))))))))) (.split .hat 0 6 false
    false (.hubcap (.one 0 3 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4
    (.two 8 9 6 .nil)))))))))) (.split .fan1 9 5 true false .reducible (.split .hat 0 5 false false
    (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2 4 (.one 3 5 (.one 4 4 (.one
    5 5 (.one 6 4 (.one 7 4 (.one 8 4 (.one 9 4 .nil))))))))))) (.split .fan1 1 5 true false
    .reducible (.split .spoke 3 5 false false (.hubcap (.one 0 3 (.one 1 5 (.one 3 5 (.one 5 5
    (.one 6 4 (.one 7 4 (.two 2 4 7 (.two 8 9 7 .nil))))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2
    4 (.one 3 5 (.one 4 4 (.one 7 4 (.two 5 6 8 (.two 8 9 7 .nil)))))))))))) (.split .spoke 1 6
    false false (.hubcap (.one 0 3 (.one 3 5 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 1 2 7
    (.two 8 9 8 .nil))))))))) (.split .spoke 3 5 true false .reducible (.split .fan1 1 5 true false
    .reducible (.split .spoke 6 5 false false (.hubcap (.one 0 4 (.one 2 3 (.one 4 4 (.one 5 4
    (.one 6 4 (.one 7 4 (.one 8 4 (.one 9 4 (.two 1 3 9 .nil)))))))))) (.split .hat 4 5 false false
    (.hubcap (.one 0 4 (.one 1 5 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 4 (.two
    8 9 8 .nil)))))))))) (.split .fan1 3 5 true false .reducible (.split .hat 5 5 false false
    (.hubcap (.one 0 4 (.one 1 5 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 4 (.one
    8 5 (.one 9 4 .nil))))))))))) (.split .hat 6 5 false false (.hubcap (.one 0 4 (.one 2 3 (.one 4
    4 (.one 7 4 (.two 1 3 9 (.two 5 6 8 (.two 8 9 8 .nil)))))))) (.hubcap (.one 0 4 (.one 2 3 (.one
    4 4 (.one 5 5 (.one 6 4 (.one 7 4 (.two 1 3 9 (.two 8 9 7 .nil))))))))))))))))))))))))

theorem hole70_ok :
    checkScript theRedpart theDruleFork [] c2holes goal70.1 goal70.2.1 goal70.2.2 hole70 =
      true := by
  decide +kernel

/-- Goal of hole 71 of the hub size 10 presentation. -/
def goal71 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 71 of the hub size 10 presentation. -/
def hole71 : Script :=
  (.similar 0 5 true)

theorem hole71_ok :
    checkScript theRedpart theDruleFork [] c2holes goal71.1 goal71.2.1 goal71.2.2 hole71 =
      true := by
  decide +kernel

/-- Goal of hole 72 of the hub size 10 presentation. -/
def goal72 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 72 of the hub size 10 presentation. -/
def hole72 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 2 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8
    9 8 .nil))))))))))

theorem hole72_ok :
    checkScript theRedpart theDruleFork [] c2holes goal72.1 goal72.2.1 goal72.2.2 hole72 =
      true := by
  decide +kernel

/-- Goal of hole 73 of the hub size 10 presentation. -/
def goal73 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 73 of the hub size 10 presentation. -/
def hole73 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 3 (.one 5 2 (.one 6 4 (.one 7 4 (.two 8
    9 8 .nil))))))))))

theorem hole73_ok :
    checkScript theRedpart theDruleFork [] c2holes goal73.1 goal73.2.1 goal73.2.2 hole73 =
      true := by
  decide +kernel

/-- Goal of hole 74 of the hub size 10 presentation. -/
def goal74 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 74 of the hub size 10 presentation. -/
def hole74 : Script :=
  (.split .spoke 8 6 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 3 (.one 5
    5 (.one 6 4 (.one 7 4 (.two 8 9 6 .nil)))))))))) (.split .spoke 9 6 false false (.hubcap (.one
    0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8 9 6
    .nil)))))))))) (.split .hat 1 5 false false (.hubcapCut (.one 0 4 (.one 1 5 (.one 2 4 (.one 4 3
    (.one 6 4 (.one 7 4 (.two 3 5 9 (.two 8 9 7 .nil)))))))) [.leaf, .leaf, .leaf, .leaf, .leaf,
    .leaf, (.node (.hole 46) (.node (.hole 47) (.node (.hole 48) (.node (.hole 49) (.node (.hole
    50) (.node (.hole 51) (.node (.hole 52) (.hole 53)))))))), .leaf]) (.split .hat 2 6 true false
    .reducible (.split .hat 0 5 true false .reducible (.split .spoke 3 6 false false (.hubcap (.one
    0 4 (.one 1 5 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 4 (.two 8 9 8
    .nil)))))))))) (.split .spoke 5 6 true false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 3
    (.one 4 2 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 4 (.one 9 5 .nil))))))))))) (.split .hat 3 5
    false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 4 (.one 6 4
    (.one 7 4 (.one 8 4 (.one 9 5 .nil))))))))))) (.split .fan1 3 5 true false .reducible (.split
    .hat 4 5 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 4 (.one 4 2 (.one 5 4 (.one
    6 4 (.one 7 4 (.one 8 4 (.one 9 5 .nil))))))))))) (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one
    3 5 (.one 4 3 (.one 7 4 (.two 5 6 7 (.two 8 9 8 .nil)))))))))))))))))))

theorem hole74_ok :
    checkScript theRedpart theDruleFork [] c2holes goal74.1 goal74.2.1 goal74.2.2 hole74 =
      true := by
  decide +kernel

/-- Goal of hole 75 of the hub size 10 presentation. -/
def goal75 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 75 of the hub size 10 presentation. -/
def hole75 : Script :=
  (.hubcapCut (.one 0 4 (.one 1 5 (.one 2 5 (.one 3 5 (.one 4 4 (.one 7 4 (.two 5 6 6 (.two 8 9 6
    .nil)))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 54) (.node (.hole 55)
    (.node (.hole 56) (.node (.hole 57) (.node (.hole 58) (.node (.hole 59) (.node (.hole 60)
    (.node (.hole 61) (.node (.hole 62) (.node (.hole 63) (.node (.hole 64) (.node (.hole 65)
    (.node (.hole 66) (.node (.hole 67) (.node (.hole 68) (.node (.hole 69) (.node .leaf (.node
    (.hole 70) (.hole 71))))))))))))))))))), (.node (.hole 72) (.node (.hole 73) (.node (.hole 74)
    (.node (.hole 75) (.node (.hole 76) (.node (.hole 77) (.node (.hole 78) (.hole 79))))))))])

theorem hole75_ok :
    checkScript theRedpart theDruleFork [] c2holes goal75.1 goal75.2.1 goal75.2.2 hole75 =
      true := by
  decide +kernel

/-- Goal of hole 76 of the hub size 10 presentation. -/
def goal76 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 76 of the hub size 10 presentation. -/
def hole76 : Script :=
  (.similar 0 2 true)

theorem hole76_ok :
    checkScript theRedpart theDruleFork [] c2holes goal76.1 goal76.2.1 goal76.2.2 hole76 =
      true := by
  decide +kernel

/-- Goal of hole 77 of the hub size 10 presentation. -/
def goal77 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 77 of the hub size 10 presentation. -/
def hole77 : Script :=
  (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 4 (.one 4 5 (.one 5 4 (.one 6 5 (.one 7 4 (.two 8
    9 8 .nil))))))))))

theorem hole77_ok :
    checkScript theRedpart theDruleFork [] c2holes goal77.1 goal77.2.1 goal77.2.2 hole77 =
      true := by
  decide +kernel

/-- Goal of hole 78 of the hub size 10 presentation. -/
def goal78 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 78 of the hub size 10 presentation. -/
def hole78 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 4 (.one 6 5 (.one 7 4 (.two 8
    9 8 .nil))))))))))

theorem hole78_ok :
    checkScript theRedpart theDruleFork [] c2holes goal78.1 goal78.2.1 goal78.2.2 hole78 =
      true := by
  decide +kernel

/-- Goal of hole 79 of the hub size 10 presentation. -/
def goal79 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 79 of the hub size 10 presentation. -/
def hole79 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 3 (.one 6 5 (.one 7 4 (.two 4 5 7 (.two 8 9 8
    .nil)))))))))

theorem hole79_ok :
    checkScript theRedpart theDruleFork [] c2holes goal79.1 goal79.2.1 goal79.2.2 hole79 =
      true := by
  decide +kernel

/-- Goal of hole 80 of the hub size 10 presentation. -/
def goal80 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 80 of the hub size 10 presentation. -/
def hole80 : Script :=
  (.split .spoke 6 5 false false (.hubcap (.one 1 5 (.one 3 4 (.one 4 4 (.one 6 5 (.one 8 4 (.one 9
    4 (.two 0 2 7 (.two 5 7 7 .nil))))))))) (.split .spoke 8 6 false false (.hubcap (.one 0 4 (.one
    1 5 (.one 2 4 (.one 3 4 (.one 5 4 (.one 6 5 (.two 4 7 8 (.two 8 9 6 .nil))))))))) (.split
    .spoke 9 6 false false (.hubcap (.one 0 3 (.one 1 5 (.one 2 4 (.one 3 4 (.one 4 5 (.one 5 4
    (.one 6 5 (.one 7 4 (.two 8 9 6 .nil)))))))))) (.split .hat 1 5 false false (.hubcap (.one 0 3
    (.one 1 4 (.one 2 4 (.one 3 4 (.one 4 5 (.one 5 4 (.one 6 5 (.one 7 4 (.two 8 9 7
    .nil)))))))))) (.split .fan1 1 5 true false .reducible (.split .hat 2 5 false false (.hubcap
    (.one 0 4 (.one 1 4 (.one 2 3 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 5 (.one 9 4 (.two 3 4 7
    .nil)))))))))) (.split .fan1 1 6 true false .reducible (.split .hat 3 5 false false (.hubcap
    (.one 0 4 (.one 1 5 (.one 2 3 (.one 5 4 (.one 6 5 (.one 7 4 (.two 3 4 7 (.two 8 9 8
    .nil))))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2 4 (.one 5 4 (.one 6 5 (.one 7 4 (.two 3 4 8
    (.two 8 9 7 .nil)))))))))))))))))

theorem hole80_ok :
    checkScript theRedpart theDruleFork [] c2holes goal80.1 goal80.2.1 goal80.2.2 hole80 =
      true := by
  decide +kernel

/-- Goal of hole 81 of the hub size 10 presentation. -/
def goal81 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 81 of the hub size 10 presentation. -/
def hole81 : Script :=
  (.similar 0 5 false)

theorem hole81_ok :
    checkScript theRedpart theDruleFork [] c2holes goal81.1 goal81.2.1 goal81.2.2 hole81 =
      true := by
  decide +kernel

/-- Goal of hole 82 of the hub size 10 presentation. -/
def goal82 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 82 of the hub size 10 presentation. -/
def hole82 : Script :=
  (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 5 4 (.one 6 5 (.one 7 4 (.two 3 4 6 (.two 8 9 8
    .nil)))))))))

theorem hole82_ok :
    checkScript theRedpart theDruleFork [] c2holes goal82.1 goal82.2.1 goal82.2.2 hole82 =
      true := by
  decide +kernel

/-- The goals of the holes of part 2. -/
def part2Holes : List ScriptGoal :=
  [goal31, goal32, goal33, goal34, goal35, goal36, goal37, goal38, goal39, goal40, goal41, goal42,
    goal43, goal44, goal45, goal46, goal47, goal48, goal49, goal50, goal51, goal52, goal53, goal54,
    goal55, goal56, goal57, goal58, goal59, goal60, goal61, goal62, goal63, goal64, goal65, goal66,
    goal67, goal68, goal69, goal70, goal71, goal72, goal73, goal74, goal75, goal76, goal77, goal78,
    goal79, goal80, goal81, goal82]

theorem part2Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part2Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole31_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole32_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole33_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole34_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole35_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole36_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole37_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole38_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole39_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole40_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole41_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole42_ok, ?_⟩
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present10
