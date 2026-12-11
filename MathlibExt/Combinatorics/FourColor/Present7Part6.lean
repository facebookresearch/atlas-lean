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
# Presentation for hub size 7, part 6

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 195 of the hub size 7 presentation. -/
def goal195 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr66 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr68 .pr59 (.cons
    .pr89 .pr59 .nil))))))))

/-- Hole 195 of the hub size 7 presentation. -/
def hole195 : Script :=
  (.hubcap (.one 0 2 (.one 1 4 (.one 6 (-1) (.two 2 5 4 (.two 3 4 1 .nil))))))

theorem hole195_ok :
    checkScript theRedpart theDruleFork [] c2holes goal195.1 goal195.2.1 goal195.2.2 hole195 =
      true := by
  decide +kernel

/-- Goal of hole 196 of the hub size 7 presentation. -/
def goal196 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons6 .pr69 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr69 .pr59 (.cons .pr68 .pr59 (.cons .pr67 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons6 .pr69 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr68 .pr59
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 196 of the hub size 7 presentation. -/
def hole196 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.two 3 4 1 (.two 5 6 3 .nil))))))

theorem hole196_ok :
    checkScript theRedpart theDruleFork [] c2holes goal196.1 goal196.2.1 goal196.2.2 hole196 =
      true := by
  decide +kernel

/-- Goal of hole 197 of the hub size 7 presentation. -/
def goal197 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 .nil))))))), (.cons .pr55 .pr59
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr68 .pr59
    (.cons .pr67 .pr55 .nil))))))))

/-- Hole 197 of the hub size 7 presentation. -/
def hole197 : Script :=
  (.split .spoke 5 6 true false .reducible (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one
    1 4 (.one 4 0 (.two 2 3 3 (.two 5 6 1 .nil)))))) (.split .hat 0 5 true false .reducible (.split
    .spoke 3 7 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2 3 (.one 3 (-1) (.one 4 0 (.one 5 1
    (.one 6 1 .nil)))))))) (.split .spoke 4 6 true false (.hubcap (.one 0 2 (.one 2 3 (.one 3 0
    (.one 4 0 (.one 6 1 (.two 1 5 4 .nil))))))) (.split .spoke 5 7 false false (.hubcap (.one 0 2
    (.one 1 4 (.one 4 0 (.one 5 0 (.one 6 1 (.two 2 3 3 .nil))))))) (.hubcap (.one 0 2 (.one 1 4
    (.one 4 0 (.one 5 0 (.one 6 1 (.two 2 3 3 .nil)))))))))))))

theorem hole197_ok :
    checkScript theRedpart theDruleFork [] c2holes goal197.1 goal197.2.1 goal197.2.2 hole197 =
      true := by
  decide +kernel

/-- Goal of hole 198 of the hub size 7 presentation. -/
def goal198 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr88 .pr59
    (.cons .pr67 .pr69 .nil))))))))

/-- Hole 198 of the hub size 7 presentation. -/
def hole198 : Script :=
  (.hubcap (.one 0 2 (.one 1 4 (.one 4 0 (.one 5 0 (.one 6 1 (.two 2 3 3 .nil)))))))

theorem hole198_ok :
    checkScript theRedpart theDruleFork [] c2holes goal198.1 goal198.2.1 goal198.2.2 hole198 =
      true := by
  decide +kernel

/-- Goal of hole 199 of the hub size 7 presentation. -/
def goal199 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr55 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr69 .nil))))))))

/-- Hole 199 of the hub size 7 presentation. -/
def hole199 : Script :=
  (.split .spoke 6 6 true false .reducible (.split .fan2 6 5 true false .reducible (.split .spoke 3
    7 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2 3 (.one 3 (-1) (.one 4 1 (.one 5 1 (.one 6 0
    .nil)))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2 3 (.one 5 0
    (.one 6 0 (.two 3 4 1 .nil))))))) (.hubcap (.one 0 2 (.one 1 4 (.one 3 0 (.one 5 1 (.one 6 0
    (.two 2 4 3 .nil)))))))))))

theorem hole199_ok :
    checkScript theRedpart theDruleFork [] c2holes goal199.1 goal199.2.1 goal199.2.2 hole199 =
      true := by
  decide +kernel

/-- Goal of hole 200 of the hub size 7 presentation. -/
def goal200 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59
    (.cons .pr77 .pr69 .nil))))))))

/-- Hole 200 of the hub size 7 presentation. -/
def hole200 : Script :=
  (.hubcap (.one 0 2 (.one 1 4 (.one 6 (-1) (.two 2 5 4 (.two 3 4 1 .nil))))))

theorem hole200_ok :
    checkScript theRedpart theDruleFork [] c2holes goal200.1 goal200.2.1 goal200.2.2 hole200 =
      true := by
  decide +kernel

/-- Goal of hole 201 of the hub size 7 presentation. -/
def goal201 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59
    (.cons .pr66 .pr69 .nil))))))))

/-- Hole 201 of the hub size 7 presentation. -/
def hole201 : Script :=
  (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2 3 (.one 3 (-1) (.one 4 0
    (.one 5 1 (.one 6 1 .nil)))))))) (.split .spoke 4 7 false false (.hubcap (.one 0 2 (.one 1 4
    (.one 2 3 (.one 3 (-1) (.one 4 (-1) (.two 5 6 3 .nil))))))) (.split .spoke 4 6 false false
    (.split .hat 2 5 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 (-1) (.one 4 0
    (.one 5 1 (.one 6 3 .nil)))))))) (.split .hat 3 5 false false (.hubcap (.one 0 2 (.one 1 3
    (.one 2 3 (.one 3 (-1) (.one 4 0 (.two 5 6 3 .nil))))))) (.hubcap (.one 0 2 (.one 1 4 (.one 2 3
    (.one 3 (-2) (.one 4 0 (.two 5 6 3 .nil))))))))) (.split .hat 2 5 false false (.hubcap (.one 0
    2 (.one 1 3 (.one 2 2 (.one 3 (-1) (.one 4 1 (.two 5 6 3 .nil))))))) (.hubcap (.one 0 2 (.one 1
    4 (.one 2 3 (.one 3 (-1) (.one 4 0 (.two 5 6 2 .nil)))))))))))

theorem hole201_ok :
    checkScript theRedpart theDruleFork [] c2holes goal201.1 goal201.2.1 goal201.2.2 hole201 =
      true := by
  decide +kernel

/-- Goal of hole 202 of the hub size 7 presentation. -/
def goal202 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr79 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr79 (.cons .pr77 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59
    (.cons .pr66 .pr69 .nil))))))))

/-- Hole 202 of the hub size 7 presentation. -/
def hole202 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.two 3 4 1 (.two 5 6 3 .nil))))))

theorem hole202_ok :
    checkScript theRedpart theDruleFork [] c2holes goal202.1 goal202.2.1 goal202.2.2 hole202 =
      true := by
  decide +kernel

/-- Goal of hole 203 of the hub size 7 presentation. -/
def goal203 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 .nil))))))), (.cons .pr55 .pr69
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr56 (.cons .pr77 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59
    (.cons .pr66 .pr79 .nil))))))))

/-- Hole 203 of the hub size 7 presentation. -/
def hole203 : Script :=
  (.hubcap (.one 0 2 (.one 6 1 (.two 2 5 3 (.two 1 3 4 (.two 1 4 4 (.two 3 4 1 .nil)))))))

theorem hole203_ok :
    checkScript theRedpart theDruleFork [] c2holes goal203.1 goal203.2.1 goal203.2.2 hole203 =
      true := by
  decide +kernel

/-- Goal of hole 204 of the hub size 7 presentation. -/
def goal204 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr69 (.cons6 .pr69 .pr69 (.cons .pr55 .pr56 (.cons7 .pr59 .pr55
    .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr66 .nil))))))), (.cons .pr55 .pr69
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr56 (.cons7 .pr59 .pr55 .pr59 (.cons .pr69 .pr59 (.cons
    .pr67 .pr59 (.cons .pr66 .pr66 .nil))))))))

/-- Hole 204 of the hub size 7 presentation. -/
def hole204 : Script :=
  (.split .hat 3 6 true false .reducible (.split .spoke 4 7 false false (.hubcap (.one 0 2 (.one 1
    3 (.one 2 3 (.one 3 (-1) (.one 4 0 (.two 5 6 3 .nil))))))) (.split .spoke 4 6 true false
    (.hubcap (.one 0 2 (.one 1 3 (.one 3 (-1) (.two 2 4 3 (.two 5 6 3 .nil)))))) (.split .spoke 5 6
    false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 3 (.one 3 0 (.one 4 0 (.one 5 1 (.one 6 1
    .nil)))))))) (.hubcap (.one 0 2 (.one 1 3 (.one 2 3 (.two 3 4 (-1) (.two 5 6 3 .nil))))))))))

theorem hole204_ok :
    checkScript theRedpart theDruleFork [] c2holes goal204.1 goal204.2.1 goal204.2.2 hole204 =
      true := by
  decide +kernel

/-- Goal of hole 205 of the hub size 7 presentation. -/
def goal205 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr56 (.cons7 .pr59 .pr69 .pr59 (.cons .pr69 .pr59 (.cons
    .pr67 .pr59 (.cons .pr66 .pr66 .nil))))))))

/-- Hole 205 of the hub size 7 presentation. -/
def hole205 : Script :=
  (.split .fan1 6 5 true false (.split .hat 0 6 true false .reducible (.split .spoke 5 6 false
    false (.hubcap (.one 0 2 (.one 1 4 (.one 4 0 (.one 5 0 (.one 6 1 (.two 2 3 3 .nil)))))))
    (.split .fan1 5 5 true false .reducible (.split .spoke 4 6 false false (.hubcap (.one 0 2 (.one
    2 3 (.one 3 0 (.one 5 1 (.one 6 1 (.two 1 4 3 .nil))))))) (.hubcap (.one 0 2 (.one 1 3 (.one 3
    (-1) (.one 5 2 (.one 6 1 (.two 2 4 3 .nil))))))))))) (.split .spoke 5 6 false false (.split
    .hat 2 5 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 1 (.one
    6 1 .nil)))))))) (.split .hat 3 5 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 3 (.one 3
    (-1) (.one 4 0 (.one 5 1 (.one 6 1 .nil)))))))) (.hubcap (.one 0 2 (.one 1 4 (.one 2 3 (.one 3
    (-1) (.one 4 0 (.one 5 1 (.one 6 1 .nil)))))))))) (.split .spoke 4 6 true false (.hubcap (.one
    0 2 (.one 1 3 (.one 3 (-1) (.two 2 4 3 (.two 5 6 3 .nil)))))) (.split .hat 2 5 false false
    (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 0 (.one 4 0 (.two 5 6 3 .nil))))))) (.split .hat
    3 5 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 3 (.one 3 (-1) (.one 4 0 (.two 5 6 3
    .nil))))))) (.hubcap (.one 0 2 (.one 1 4 (.one 2 3 (.one 3 (-1) (.one 4 (-1) (.two 5 6 3
    .nil))))))))))))

theorem hole205_ok :
    checkScript theRedpart theDruleFork [] c2holes goal205.1 goal205.2.1 goal205.2.2 hole205 =
      true := by
  decide +kernel

/-- Goal of hole 206 of the hub size 7 presentation. -/
def goal206 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons6
    .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons
    .pr69 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons6 .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr79
    .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 206 of the hub size 7 presentation. -/
def hole206 : Script :=
  .reducible

theorem hole206_ok :
    checkScript theRedpart theDruleFork [] c2holes goal206.1 goal206.2.1 goal206.2.2 hole206 =
      true := by
  decide +kernel

/-- Goal of hole 207 of the hub size 7 presentation. -/
def goal207 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons6
    .pr55 .pr66 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr69 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons6 .pr55 .pr66 (.cons .pr55 .pr59 (.cons .pr79
    .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 207 of the hub size 7 presentation. -/
def hole207 : Script :=
  (.split .hat 2 6 true false .reducible (.split .spoke 6 6 false false (.similar 0 4 true) (.split
    .hat 0 6 true false .reducible (.split .spoke 3 7 false false (.hubcap (.one 0 3 (.one 1 3
    (.one 2 2 (.one 3 (-1) (.one 4 1 (.one 5 1 (.one 6 1 .nil)))))))) (.split .spoke 4 7 false
    false (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 0 (.one 4 0 (.one 5 1 (.one 6 1
    .nil)))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 1
    (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 0
    (.one 4 0 (.one 5 0 (.one 6 1 .nil))))))))))))))

theorem hole207_ok :
    checkScript theRedpart theDruleFork [] c2holes goal207.1 goal207.2.1 goal207.2.2 hole207 =
      true := by
  decide +kernel

/-- Goal of hole 208 of the hub size 7 presentation. -/
def goal208 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons6 .pr55 .pr79 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 .nil))))))))

/-- Hole 208 of the hub size 7 presentation. -/
def hole208 : Script :=
  (.split .hat 2 5 false false (.similar 0 4 true) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 5 0
    (.one 6 (-1) (.two 3 4 0 .nil))))))))

theorem hole208_ok :
    checkScript theRedpart theDruleFork [] c2holes goal208.1 goal208.2.1 goal208.2.2 hole208 =
      true := by
  decide +kernel

/-- Goal of hole 209 of the hub size 7 presentation. -/
def goal209 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr55 .pr79 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons6 .pr55 .pr79 (.cons .pr55 .pr79 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 209 of the hub size 7 presentation. -/
def hole209 : Script :=
  (.split .spoke 6 6 false false (.similar 0 4 true) (.split .hat 0 6 true false .reducible (.split
    .spoke 3 7 false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 (-1) (.one 4 1 (.one 5 1
    (.one 6 1 .nil)))))))) (.split .spoke 4 7 false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 2
    (.one 3 0 (.one 4 0 (.one 5 1 (.one 6 1 .nil)))))))) (.split .spoke 5 6 false false (.hubcap
    (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.hubcap
    (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))))))))

theorem hole209_ok :
    checkScript theRedpart theDruleFork [] c2holes goal209.1 goal209.2.1 goal209.2.2 hole209 =
      true := by
  decide +kernel

/-- Goal of hole 210 of the hub size 7 presentation. -/
def goal210 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons6 .pr55 .pr79 (.cons .pr55 .pr56 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 210 of the hub size 7 presentation. -/
def hole210 : Script :=
  (.split .spoke 6 6 true false .reducible (.split .hat 3 5 true false .reducible (.split .fan2 6 5
    true false .reducible (.split .hat 2 5 false false (.similar 0 4 true) (.hubcap (.one 0 3 (.one
    1 5 (.one 2 3 (.one 3 (-1) (.one 4 1 (.one 5 0 (.one 6 (-1) .nil))))))))))))

theorem hole210_ok :
    checkScript theRedpart theDruleFork [] c2holes goal210.1 goal210.2.1 goal210.2.2 hole210 =
      true := by
  decide +kernel

/-- Goal of hole 211 of the hub size 7 presentation. -/
def goal211 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr56 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr66 (.cons6 .pr55 .pr79 (.cons .pr55 .pr56 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 211 of the hub size 7 presentation. -/
def hole211 : Script :=
  (.split .spoke 6 6 true false .reducible (.split .fan2 6 5 true false .reducible (.split .hat 2 5
    false false (.similar 0 4 true) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 5 0 (.one 6 (-1)
    (.two 3 4 0 .nil))))))))))

theorem hole211_ok :
    checkScript theRedpart theDruleFork [] c2holes goal211.1 goal211.2.1 goal211.2.2 hole211 =
      true := by
  decide +kernel

/-- Goal of hole 212 of the hub size 7 presentation. -/
def goal212 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr79 (.cons6 .pr55 .pr79 (.cons .pr55 .pr56 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 212 of the hub size 7 presentation. -/
def hole212 : Script :=
  (.split .hat 2 5 false false (.similar 0 4 true) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 5 0
    (.one 6 (-1) (.two 3 4 0 .nil))))))))

theorem hole212_ok :
    checkScript theRedpart theDruleFork [] c2holes goal212.1 goal212.2.1 goal212.2.2 hole212 =
      true := by
  decide +kernel

/-- Goal of hole 213 of the hub size 7 presentation. -/
def goal213 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr79 (.cons6 .pr55 .pr79 (.cons .pr55 .pr56 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 213 of the hub size 7 presentation. -/
def hole213 : Script :=
  (.split .hat 3 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 4 0 (.one 5 0 (.one 6 1 (.two 2 3
    2 .nil))))))) (.split .spoke 3 7 false false (.split .spoke 5 7 false false (.hubcap (.one 0 3
    (.one 1 5 (.one 2 3 (.one 3 (-1) (.one 4 0 (.one 5 (-1) (.one 6 1 .nil)))))))) (.split .hat 2 5
    false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 3 (-1) (.one 4 0 (.one 5 0 (.one 6 1
    .nil)))))))) (.split .hat 6 5 false false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-1)
    (.one 4 0 (.one 5 (-1) (.one 6 1 .nil)))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3
    (-1) (.one 4 0 (.one 5 (-1) (.one 6 1 .nil))))))))))) (.split .fan1 3 5 true false .reducible
    (.split .hat 2 5 false false (.split .spoke 4 7 false false (.hubcap (.one 0 3 (.one 1 4 (.one
    2 2 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.split .spoke 5 7 false false
    (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 (-1) (.one 6 1 .nil))))))))
    (.split .hat 4 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 3 0 (.one 4 0 (.one 5
    0 (.one 6 1 .nil)))))))) (.split .hat 6 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 2
    (.one 3 1 (.one 4 0 (.one 5 (-1) (.one 6 1 .nil)))))))) (.hubcap (.one 0 3 (.one 1 4 (.one 2 2
    (.one 3 1 (.one 4 0 (.one 5 (-1) (.one 6 1 .nil)))))))))))) (.split .spoke 5 7 false false
    (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-1) (.one 4 0 (.one 5 (-1) (.one 6 1
    .nil)))))))) (.split .hat 6 5 false false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-1)
    (.one 4 0 (.one 5 (-1) (.one 6 1 .nil)))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3
    (-1) (.one 4 0 (.one 5 (-1) (.one 6 1 .nil))))))))))))))

theorem hole213_ok :
    checkScript theRedpart theDruleFork [] c2holes goal213.1 goal213.2.1 goal213.2.2 hole213 =
      true := by
  decide +kernel

/-- Goal of hole 214 of the hub size 7 presentation. -/
def goal214 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr79 (.cons6 .pr55 .pr79 (.cons .pr55 .pr56 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 214 of the hub size 7 presentation. -/
def hole214 : Script :=
  (.split .hat 6 5 true false .reducible (.split .spoke 3 7 false false (.split .spoke 4 7 false
    false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-1) (.one 4 (-1) (.one 5 0 (.one 6 1
    .nil)))))))) (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 3 (-1)
    (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.split .hat 3 5 false false (.hubcap (.one 0 3
    (.one 1 4 (.one 2 3 (.one 3 (-1) (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.hubcap (.one 0 3
    (.one 1 5 (.one 2 3 (.one 3 (-2) (.one 4 0 (.one 5 0 (.one 6 1 .nil))))))))))) (.split .hat 2 5
    false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 1
    .nil)))))))) (.split .hat 3 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 (-1)
    (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-1)
    (.one 4 (-1) (.one 5 0 (.one 6 1 .nil))))))))))))

theorem hole214_ok :
    checkScript theRedpart theDruleFork [] c2holes goal214.1 goal214.2.1 goal214.2.2 hole214 =
      true := by
  decide +kernel

/-- Goal of hole 215 of the hub size 7 presentation. -/
def goal215 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons6 .pr55 .pr66 (.cons .pr55 .pr59 (.cons .pr79
    .pr59 (.cons .pr66 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons6 .pr55 .pr66 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 .nil))))))))

/-- Hole 215 of the hub size 7 presentation. -/
def hole215 : Script :=
  (.split .hat 2 6 true false .reducible (.split .spoke 6 6 false false (.similar 1 4 true) (.split
    .hat 0 6 true false .reducible (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 0 (.one 4 0 (.one
    5 1 (.one 6 1 .nil)))))))))))

theorem hole215_ok :
    checkScript theRedpart theDruleFork [] c2holes goal215.1 goal215.2.1 goal215.2.2 hole215 =
      true := by
  decide +kernel

/-- Goal of hole 216 of the hub size 7 presentation. -/
def goal216 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr56 .pr55 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons6 .pr55 .pr79 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr55
    (.cons .pr69 .pr59 .nil))))))))

/-- Hole 216 of the hub size 7 presentation. -/
def hole216 : Script :=
  .reducible

theorem hole216_ok :
    checkScript theRedpart theDruleFork [] c2holes goal216.1 goal216.2.1 goal216.2.2 hole216 =
      true := by
  decide +kernel

/-- Goal of hole 217 of the hub size 7 presentation. -/
def goal217 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons6 .pr55 .pr79 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69
    (.cons .pr79 .pr59 .nil))))))))

/-- Hole 217 of the hub size 7 presentation. -/
def hole217 : Script :=
  (.split .hat 2 5 false false (.similar 1 4 true) (.split .hat 5 6 false false (.hubcap (.one 0 3
    (.one 1 5 (.one 2 3 (.one 4 0 (.one 5 0 (.two 3 6 (-1) .nil))))))) (.split .fan1 4 5 true false
    .reducible (.split .fan1 5 5 true false .reducible (.split .spoke 3 7 false true (.split .spoke
    6 7 false false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-1) (.one 6 (-1) (.two 4 5 1
    .nil))))))) (.split .hat 6 5 true false .reducible (.split .hat 3 5 true false (.hubcap (.one 0
    3 (.one 1 5 (.one 2 3 (.one 3 (-1) (.one 4 0 (.one 5 1 (.one 6 (-1) .nil)))))))) (.split .hat 4
    5 false false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-1) (.one 4 0 (.one 5 0 (.one 6 0
    .nil)))))))) (.split .hat 0 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 (-1)
    (.one 4 0 (.one 5 1 (.one 6 (-1) .nil)))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3
    (-1) (.one 4 0 (.one 5 1 (.one 6 (-1) .nil))))))))))))) (.split .spoke 6 7 false false
    (.similar 0 4 true) (.split .hat 4 5 true false .reducible (.split .hat 6 5 true false
    .reducible (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 4 0 (.one 5 0 (.two 3 6 (-1)
    .nil)))))))))))))))

theorem hole217_ok :
    checkScript theRedpart theDruleFork [] c2holes goal217.1 goal217.2.1 goal217.2.2 hole217 =
      true := by
  decide +kernel

/-- Goal of hole 218 of the hub size 7 presentation. -/
def goal218 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons6 .pr55 .pr79 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69
    (.cons .pr66 .pr59 .nil))))))))

/-- Hole 218 of the hub size 7 presentation. -/
def hole218 : Script :=
  (.split .hat 6 5 true false .reducible (.split .hat 0 6 true false .reducible (.split .spoke 3 7
    true false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 (-1) (.one 4 0 (.one 5 0 (.one 6 1
    .nil)))))))) (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 3 (-1)
    (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.split .hat 3 5 false false (.hubcap (.one 0 3
    (.one 1 4 (.one 2 3 (.one 3 (-1) (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.hubcap (.one 0 3
    (.one 1 5 (.one 2 3 (.one 3 (-2) (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))))))))

theorem hole218_ok :
    checkScript theRedpart theDruleFork [] c2holes goal218.1 goal218.2.1 goal218.2.2 hole218 =
      true := by
  decide +kernel

/-- Goal of hole 219 of the hub size 7 presentation. -/
def goal219 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons6 .pr55 .pr79 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59
    (.cons .pr69 .pr59 .nil))))))))

/-- Hole 219 of the hub size 7 presentation. -/
def hole219 : Script :=
  (.split .spoke 6 6 false false (.similar 0 4 true) (.split .hat 0 6 true false .reducible (.split
    .spoke 3 7 false false (.split .spoke 5 7 false false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3
    (.one 3 (-1) (.one 4 0 (.one 5 (-1) (.one 6 1 .nil)))))))) (.split .hat 5 5 true false
    .reducible (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 3 (-1)
    (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.split .hat 3 5 false false (.hubcap (.one 0 3
    (.one 1 4 (.one 2 3 (.one 3 (-1) (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.split .hat 6 5
    false false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-1) (.one 4 0 (.one 5 (-1) (.one 6
    1 .nil)))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-1) (.one 4 0 (.one 5 (-1) (.one
    6 1 .nil))))))))))))) (.split .hat 4 5 true false .reducible (.split .hat 2 5 false false
    (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 1 .nil))))))))
    (.split .hat 3 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 (-1) (.one 4 0
    (.one 5 0 (.one 6 1 .nil)))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-1) (.one 4 0
    (.one 5 (-1) (.one 6 1 .nil))))))))))))))

theorem hole219_ok :
    checkScript theRedpart theDruleFork [] c2holes goal219.1 goal219.2.1 goal219.2.2 hole219 =
      true := by
  decide +kernel

/-- Goal of hole 220 of the hub size 7 presentation. -/
def goal220 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 220 of the hub size 7 presentation. -/
def hole220 : Script :=
  (.similar 0 4 true)

theorem hole220_ok :
    checkScript theRedpart theDruleFork [] c2holes goal220.1 goal220.2.1 goal220.2.2 hole220 =
      true := by
  decide +kernel

/-- Goal of hole 221 of the hub size 7 presentation. -/
def goal221 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr55
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 221 of the hub size 7 presentation. -/
def hole221 : Script :=
  .reducible

theorem hole221_ok :
    checkScript theRedpart theDruleFork [] c2holes goal221.1 goal221.2.1 goal221.2.2 hole221 =
      true := by
  decide +kernel

/-- Goal of hole 222 of the hub size 7 presentation. -/
def goal222 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 222 of the hub size 7 presentation. -/
def hole222 : Script :=
  .reducible

theorem hole222_ok :
    checkScript theRedpart theDruleFork [] c2holes goal222.1 goal222.2.1 goal222.2.2 hole222 =
      true := by
  decide +kernel

/-- Goal of hole 223 of the hub size 7 presentation. -/
def goal223 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons6
    .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons
    .pr66 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons6 .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr66
    .pr69 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 223 of the hub size 7 presentation. -/
def hole223 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 1 (.one 6 1 .nil))))))))

theorem hole223_ok :
    checkScript theRedpart theDruleFork [] c2holes goal223.1 goal223.2.1 goal223.2.2 hole223 =
      true := by
  decide +kernel

/-- Goal of hole 224 of the hub size 7 presentation. -/
def goal224 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr56 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons6 .pr59 .pr69 (.cons .pr55 .pr59 (.cons .pr66 .pr66
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 224 of the hub size 7 presentation. -/
def hole224 : Script :=
  (.split .hat 2 5 true false .reducible (.split .fan1 3 5 true false .reducible (.split .spoke 4 7
    false false (.hubcap (.one 0 3 (.one 2 2 (.one 3 1 (.one 4 0 (.one 6 1 (.two 1 5 3 .nil)))))))
    (.split .spoke 5 7 false false (.hubcap (.one 0 3 (.one 2 2 (.one 3 1 (.one 4 1 (.one 6 1 (.two
    1 5 2 .nil))))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 1
    (.one 4 1 (.one 5 1 (.one 6 1 .nil)))))))) (.split .hat 0 6 true false .reducible (.split .hat
    4 6 false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 (-1) (.one 5 0 (.one 6
    1 .nil)))))))) (.split .hat 4 5 true false (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 1
    (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.split .hat 5 6 true false (.hubcap (.one 0 3 (.one
    1 3 (.one 2 2 (.one 3 1 (.one 6 1 (.two 4 5 0 .nil))))))) (.split .hat 6 5 false false (.hubcap
    (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 (-1) (.one 6 1 .nil)))))))) (.hubcap
    (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 (-1) (.one 6 1 .nil))))))))))))))))))

theorem hole224_ok :
    checkScript theRedpart theDruleFork [] c2holes goal224.1 goal224.2.1 goal224.2.2 hole224 =
      true := by
  decide +kernel

/-- Goal of hole 225 of the hub size 7 presentation. -/
def goal225 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr56 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr56 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr66
    (.cons6 .pr59 .pr69 (.cons .pr55 .pr59 (.cons .pr66 .pr79 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr66 .pr59 .nil))))))))

/-- Hole 225 of the hub size 7 presentation. -/
def hole225 : Script :=
  (.similar 0 4 true)

theorem hole225_ok :
    checkScript theRedpart theDruleFork [] c2holes goal225.1 goal225.2.1 goal225.2.2 hole225 =
      true := by
  decide +kernel

/-- Goal of hole 226 of the hub size 7 presentation. -/
def goal226 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr56 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr79 (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr66
    .pr79 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 .nil))))))), (.cons .pr55 .pr79
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr66 .pr79 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr66 .pr59 .nil))))))))

/-- Hole 226 of the hub size 7 presentation. -/
def hole226 : Script :=
  (.split .spoke 4 7 false false (.hubcap (.one 1 3 (.one 3 1 (.one 6 1 (.two 0 5 3 (.two 2 4 2
    .nil)))))) (.split .spoke 5 7 false false (.hubcap (.one 1 3 (.one 3 1 (.one 6 1 (.two 0 5 2
    (.two 2 4 3 .nil)))))) (.split .hat 4 6 false false (.hubcap (.one 1 3 (.one 3 1 (.one 4 (-1)
    (.one 5 1 (.one 6 1 (.two 0 2 5 .nil))))))) (.split .hat 4 5 true false (.hubcap (.one 1 3
    (.one 3 1 (.one 6 1 (.two 0 5 3 (.two 2 4 2 .nil)))))) (.split .hat 2 5 true false (.hubcap
    (.one 0 2 (.one 1 3 (.one 2 3 (.one 3 1 (.one 4 (-1) (.one 5 1 (.one 6 1 .nil)))))))) (.split
    .hat 1 5 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 1 (.one
    6 1 .nil)))))))) (.split .hat 2 6 true false .reducible (.split .hat 5 6 true false (.hubcap
    (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 1 (.one 6 1 (.two 4 5 0 .nil))))))) (.split .hat 6 5
    false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 (-1) (.one 6 1
    .nil)))))))) (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 (-1) (.one 6 1
    .nil)))))))))))))))))

theorem hole226_ok :
    checkScript theRedpart theDruleFork [] c2holes goal226.1 goal226.2.1 goal226.2.2 hole226 =
      true := by
  decide +kernel

/-- Goal of hole 227 of the hub size 7 presentation. -/
def goal227 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr56 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr79
    (.cons6 .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr66 .pr79 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr66 .pr59 .nil))))))))

/-- Hole 227 of the hub size 7 presentation. -/
def hole227 : Script :=
  (.split .spoke 4 7 false true (.split .spoke 5 7 false false (.hubcap (.one 0 3 (.one 3 1 (.one 6
    1 (.two 1 5 3 (.two 2 4 2 .nil)))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 1 3
    (.one 3 1 (.one 5 1 (.one 6 1 (.two 2 4 2 .nil))))))) (.split .hat 2 5 false false (.hubcap
    (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.split .hat
    6 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 1 (.one 4 (-1) (.one 5 (-1)
    (.one 6 1 .nil)))))))) (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 1 (.one 4 (-1) (.one 5
    (-1) (.one 6 1 .nil)))))))))))) (.split .spoke 5 7 false false (.similar 0 4 true) (.split .hat
    4 5 true true (.split .fan1 4 5 true false .reducible (.split .hat 1 5 false false (.hubcap
    (.one 0 2 (.one 1 3 (.one 3 1 (.one 5 1 (.one 6 1 (.two 2 4 2 .nil))))))) (.split .hat 2 5
    false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 0 (.one 6 1
    .nil)))))))) (.split .hat 6 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 1
    (.one 4 (-1) (.one 5 (-1) (.one 6 1 .nil)))))))) (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3
    1 (.one 4 (-1) (.one 5 (-1) (.one 6 1 .nil)))))))))))) (.split .hat 6 5 true false (.similar 0
    4 true) (.split .hat 5 5 true false (.hubcap (.one 0 3 (.one 3 1 (.one 6 1 (.two 1 5 3 (.two 2
    4 2 .nil)))))) (.split .hat 1 5 false true (.split .hat 2 5 false false (.hubcap (.one 0 2
    (.one 1 2 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 1 (.one 6 1 .nil)))))))) (.hubcap (.one 0 2
    (.one 1 3 (.one 2 3 (.one 3 1 (.one 4 (-1) (.one 5 1 (.one 6 1 .nil))))))))) (.split .hat 2 5
    false false (.similar 0 4 true) (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 1 (.one 4 (-1)
    (.one 5 (-1) (.one 6 1 .nil)))))))))))))))

theorem hole227_ok :
    checkScript theRedpart theDruleFork [] c2holes goal227.1 goal227.2.1 goal227.2.2 hole227 =
      true := by
  decide +kernel

/-- Goal of hole 228 of the hub size 7 presentation. -/
def goal228 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69
    (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 228 of the hub size 7 presentation. -/
def hole228 : Script :=
  (.split .hat 6 5 true false .reducible (.split .spoke 4 7 false false (.split .hat 1 5 false
    false (.hubcap (.one 0 2 (.one 1 3 (.one 2 3 (.one 3 1 (.one 4 (-2) (.two 5 6 3 .nil)))))))
    (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 1 (.one 4 (-2) (.one 5 0 (.one 6 1 .nil)))))))))
    (.split .hat 4 5 true false .reducible (.split .hat 5 5 true false .reducible (.split .hat 1 5
    false false (.hubcap (.one 0 2 (.one 1 3 (.one 3 1 (.two 2 4 2 (.two 5 6 2 .nil)))))) (.split
    .hat 0 6 true false .reducible (.split .fan1 1 5 true false .reducible (.split .hat 2 5 false
    false (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 0 (.one 6 1
    .nil)))))))) (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 1 (.one 4 (-2) (.one 5 0 (.one 6 1
    .nil))))))))))))))))

theorem hole228_ok :
    checkScript theRedpart theDruleFork [] c2holes goal228.1 goal228.2.1 goal228.2.2 hole228 =
      true := by
  decide +kernel

/-- Goal of hole 229 of the hub size 7 presentation. -/
def goal229 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons
    .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons .pr69 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 229 of the hub size 7 presentation. -/
def hole229 : Script :=
  (.split .spoke 5 6 false false (.similar 0 4 true) .reducible)

theorem hole229_ok :
    checkScript theRedpart theDruleFork [] c2holes goal229.1 goal229.2.1 goal229.2.2 hole229 =
      true := by
  decide +kernel

/-- Goal of hole 230 of the hub size 7 presentation. -/
def goal230 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 .nil))))))))

/-- Hole 230 of the hub size 7 presentation. -/
def hole230 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 0 (.two 1 3 5 .nil)))))))

theorem hole230_ok :
    checkScript theRedpart theDruleFork [] c2holes goal230.1 goal230.2.1 goal230.2.2 hole230 =
      true := by
  decide +kernel

/-- Goal of hole 231 of the hub size 7 presentation. -/
def goal231 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 231 of the hub size 7 presentation. -/
def hole231 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 3 (.one 4 0 (.one 5 0 (.one 6 3 .nil))))))))

theorem hole231_ok :
    checkScript theRedpart theDruleFork [] c2holes goal231.1 goal231.2.1 goal231.2.2 hole231 =
      true := by
  decide +kernel

/-- Goal of hole 232 of the hub size 7 presentation. -/
def goal232 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 232 of the hub size 7 presentation. -/
def hole232 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 0 (.one 4 0 (.one 5 0 (.two 1 6 5 .nil)))))))

theorem hole232_ok :
    checkScript theRedpart theDruleFork [] c2holes goal232.1 goal232.2.1 goal232.2.2 hole232 =
      true := by
  decide +kernel

/-- Goal of hole 233 of the hub size 7 presentation. -/
def goal233 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr79
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr79 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 233 of the hub size 7 presentation. -/
def hole233 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 0 (.two 1 6 5 .nil)))))))

theorem hole233_ok :
    checkScript theRedpart theDruleFork [] c2holes goal233.1 goal233.2.1 goal233.2.2 hole233 =
      true := by
  decide +kernel

/-- Goal of hole 234 of the hub size 7 presentation. -/
def goal234 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr79 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr56 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 234 of the hub size 7 presentation. -/
def hole234 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 1 (.two 1 3 5 .nil)))))))

theorem hole234_ok :
    checkScript theRedpart theDruleFork [] c2holes goal234.1 goal234.2.1 goal234.2.2 hole234 =
      true := by
  decide +kernel

/-- Goal of hole 235 of the hub size 7 presentation. -/
def goal235 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr56 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr69
    .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr77 .pr59 .nil))))))), (.cons .pr55 .pr56
    (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr79
    .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 235 of the hub size 7 presentation. -/
def hole235 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 2 (.one 4 0 (.one 5 0 (.two 1 6 4 .nil)))))))

theorem hole235_ok :
    checkScript theRedpart theDruleFork [] c2holes goal235.1 goal235.2.1 goal235.2.2 hole235 =
      true := by
  decide +kernel

/-- Goal of hole 236 of the hub size 7 presentation. -/
def goal236 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr56 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr69
    .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr77 .pr59 .nil))))))), (.cons .pr55 .pr56
    (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr79
    .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 236 of the hub size 7 presentation. -/
def hole236 : Script :=
  (.split .spoke 4 7 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 0 (.two 1
    6 5 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 2 (.one 4 0
    (.one 5 0 (.two 1 6 4 .nil))))))) (.split .fan2 6 5 true false .reducible (.split .spoke 5 7
    false false (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 1 (.two 1 3 5 .nil)))))))
    (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 2 (.two 1
    3 4 .nil))))))) (.hubcap (.one 0 2 (.one 1 4 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 0 (.one 6 1
    .nil)))))))))))))

theorem hole236_ok :
    checkScript theRedpart theDruleFork [] c2holes goal236.1 goal236.2.1 goal236.2.2 hole236 =
      true := by
  decide +kernel

/-- Goal of hole 237 of the hub size 7 presentation. -/
def goal237 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr56 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr55
    .pr55 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr77 .pr59 .nil))))))), (.cons .pr55 .pr56
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr79
    .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 237 of the hub size 7 presentation. -/
def hole237 : Script :=
  .reducible

theorem hole237_ok :
    checkScript theRedpart theDruleFork [] c2holes goal237.1 goal237.2.1 goal237.2.2 hole237 =
      true := by
  decide +kernel

/-- Goal of hole 238 of the hub size 7 presentation. -/
def goal238 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr56 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr55 .pr69 (.cons .pr89 .pr59 (.cons .pr79 .pr59
    (.cons .pr77 .pr59 .nil))))))))

/-- Hole 238 of the hub size 7 presentation. -/
def hole238 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 3 (.two 1 3 3 .nil)))))))

theorem hole238_ok :
    checkScript theRedpart theDruleFork [] c2holes goal238.1 goal238.2.1 goal238.2.2 hole238 =
      true := by
  decide +kernel

/-- Goal of hole 239 of the hub size 7 presentation. -/
def goal239 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr56 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr89 .pr59
    (.cons .pr77 .pr59 .nil))))))))

/-- Hole 239 of the hub size 7 presentation. -/
def hole239 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 2 (.two 1 3 4 .nil)))))))

theorem hole239_ok :
    checkScript theRedpart theDruleFork [] c2holes goal239.1 goal239.2.1 goal239.2.2 hole239 =
      true := by
  decide +kernel

/-- The goals of the holes of part 6. -/
def part6Holes : List ScriptGoal :=
  [goal195, goal196, goal197, goal198, goal199, goal200, goal201, goal202, goal203, goal204,
    goal205, goal206, goal207, goal208, goal209, goal210, goal211, goal212, goal213, goal214,
    goal215, goal216, goal217, goal218, goal219, goal220, goal221, goal222, goal223, goal224,
    goal225, goal226, goal227, goal228, goal229, goal230, goal231, goal232, goal233, goal234,
    goal235, goal236, goal237, goal238, goal239]

theorem part6Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part6Holes, g.Holds := by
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
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole210_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole211_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole212_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole213_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole214_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole215_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole216_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole217_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole218_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole219_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole220_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole221_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole222_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole223_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole224_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole225_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole226_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole227_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole228_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole229_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole230_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole231_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole232_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole233_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole234_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole235_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole236_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole237_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole238_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole239_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
