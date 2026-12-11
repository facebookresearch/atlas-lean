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
# Presentation for hub size 8, part 13

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the presentation script for hub size 8, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Goal of hole 476 of the hub size 8 presentation. -/
def goal476 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr77 .pr56 (.cons .pr67 .pr56
    (.cons .pr66 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr69 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 476 of the hub size 8 presentation. -/
def hole476 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 4 3 (.one 5 1 (.one 6 3 (.one 7
    3 (.two 2 3 5 .nil)))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2
    2 (.one 3 2 (.one 4 3 (.one 5 1 (.one 6 3 (.one 7 4 .nil))))))))) (.split .hat 1 5 true false
    (.hubcap (.one 0 3 (.one 4 3 (.two 1 6 5 (.two 2 3 5 (.two 5 7 4 .nil)))))) (.split .hat 2 5
    false false (.hubcap (.one 0 3 (.one 1 2 (.one 4 3 (.one 7 4 (.two 2 3 5 (.two 5 6 3
    .nil))))))) (.hubcap (.one 0 2 (.one 1 4 (.one 4 3 (.one 5 1 (.one 6 2 (.one 7 3 (.two 2 3 4
    .nil))))))))))))

theorem hole476_ok :
    checkScript theRedpart theDruleFork [] c2holes goal476.1 goal476.2.1 goal476.2.2 hole476 =
      true := by
  decide +kernel

/-- Goal of hole 477 of the hub size 8 presentation. -/
def goal477 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr69 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr56
    (.cons .pr66 .pr56 (.cons .pr55 .pr69 (.cons .pr77 .pr69 (.cons .pr66 .pr69 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 477 of the hub size 8 presentation. -/
def hole477 : Script :=
  (.hubcap (.one 4 2 (.one 5 1 (.one 6 3 (.one 7 4 (.two 0 1 5 (.two 2 3 5 .nil)))))))

theorem hole477_ok :
    checkScript theRedpart theDruleFork [] c2holes goal477.1 goal477.2.1 goal477.2.2 hole477 =
      true := by
  decide +kernel

/-- Goal of hole 478 of the hub size 8 presentation. -/
def goal478 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr56
    (.cons .pr66 .pr56 (.cons .pr55 .pr55 (.cons .pr77 .pr69 (.cons .pr66 .pr69 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 478 of the hub size 8 presentation. -/
def hole478 : Script :=
  (.split .fan1 3 5 true false .reducible (.split .hat 7 5 false false (.hubcap (.one 4 3 (.one 5 1
    (.one 6 2 (.one 7 3 (.two 0 1 5 (.two 2 3 6 .nil))))))) (.split .fan1 6 5 true false .reducible
    (.split .spoke 0 6 true false (.hubcap (.one 4 3 (.one 7 4 (.two 0 1 5 (.two 2 3 5 (.two 5 6 3
    .nil)))))) (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 1 0 (.one 2 4 (.one 3 2
    (.one 4 3 (.one 5 1 (.one 6 3 (.one 7 3 .nil))))))))) (.split .hat 2 5 false false (.hubcap
    (.one 4 3 (.one 5 1 (.one 6 3 (.one 7 3 (.two 0 3 7 (.two 1 2 3 .nil))))))) (.hubcap (.one 0 3
    (.one 4 3 (.one 5 1 (.one 7 3 (.two 1 6 4 (.two 2 3 6 .nil)))))))))))))

theorem hole478_ok :
    checkScript theRedpart theDruleFork [] c2holes goal478.1 goal478.2.1 goal478.2.2 hole478 =
      true := by
  decide +kernel

/-- Goal of hole 479 of the hub size 8 presentation. -/
def goal479 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 479 of the hub size 8 presentation. -/
def hole479 : Script :=
  (.hubcap (.one 4 2 (.one 7 3 (.two 0 1 5 (.two 2 3 4 (.two 5 6 6 .nil))))))

theorem hole479_ok :
    checkScript theRedpart theDruleFork [] c2holes goal479.1 goal479.2.1 goal479.2.2 hole479 =
      true := by
  decide +kernel

/-- Goal of hole 480 of the hub size 8 presentation. -/
def goal480 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 480 of the hub size 8 presentation. -/
def hole480 : Script :=
  (.hubcap (.one 4 2 (.one 7 3 (.two 0 1 4 (.two 2 3 5 (.two 5 6 6 .nil))))))

theorem hole480_ok :
    checkScript theRedpart theDruleFork [] c2holes goal480.1 goal480.2.1 goal480.2.2 hole480 =
      true := by
  decide +kernel

/-- Goal of hole 481 of the hub size 8 presentation. -/
def goal481 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr79 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 481 of the hub size 8 presentation. -/
def hole481 : Script :=
  (.hubcap (.one 0 2 (.one 4 2 (.one 7 3 (.two 5 6 6 (.two 1 2 4 (.two 1 3 5 (.two 2 3 6
    .nil))))))))

theorem hole481_ok :
    checkScript theRedpart theDruleFork [] c2holes goal481.1 goal481.2.1 goal481.2.2 hole481 =
      true := by
  decide +kernel

/-- Goal of hole 482 of the hub size 8 presentation. -/
def goal482 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr79
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 482 of the hub size 8 presentation. -/
def hole482 : Script :=
  (.hubcap (.one 0 4 (.one 1 0 (.one 4 2 (.one 5 4 (.one 6 3 (.one 7 3 (.two 2 3 4 .nil))))))))

theorem hole482_ok :
    checkScript theRedpart theDruleFork [] c2holes goal482.1 goal482.2.1 goal482.2.2 hole482 =
      true := by
  decide +kernel

/-- Goal of hole 483 of the hub size 8 presentation. -/
def goal483 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr67 .pr79 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 483 of the hub size 8 presentation. -/
def hole483 : Script :=
  (.hubcap (.one 0 4 (.one 3 2 (.one 4 2 (.one 7 3 (.two 1 2 3 (.two 5 6 6 .nil)))))))

theorem hole483_ok :
    checkScript theRedpart theDruleFork [] c2holes goal483.1 goal483.2.1 goal483.2.2 hole483 =
      true := by
  decide +kernel

/-- Goal of hole 484 of the hub size 8 presentation. -/
def goal484 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 484 of the hub size 8 presentation. -/
def hole484 : Script :=
  (.hubcap (.one 4 2 (.one 7 2 (.two 0 1 5 (.two 2 3 6 (.two 5 6 5 .nil))))))

theorem hole484_ok :
    checkScript theRedpart theDruleFork [] c2holes goal484.1 goal484.2.1 goal484.2.2 hole484 =
      true := by
  decide +kernel

/-- Goal of hole 485 of the hub size 8 presentation. -/
def goal485 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr77 .pr59 (.cons .pr66 .pr56
    (.cons .pr66 .pr56 (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons6 .pr59 .pr55
    (.cons .pr55 .pr55 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr67 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons6 .pr59 .pr55 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 485 of the hub size 8 presentation. -/
def hole485 : Script :=
  .reducible

theorem hole485_ok :
    checkScript theRedpart theDruleFork [] c2holes goal485.1 goal485.2.1 goal485.2.2 hole485 =
      true := by
  decide +kernel

/-- Goal of hole 486 of the hub size 8 presentation. -/
def goal486 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr67 .pr66 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons6 .pr59 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 486 of the hub size 8 presentation. -/
def hole486 : Script :=
  (.hubcap (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 3 (.two 0 1 4 (.two 2 3 5 .nil)))))))

theorem hole486_ok :
    checkScript theRedpart theDruleFork [] c2holes goal486.1 goal486.2.1 goal486.2.2 hole486 =
      true := by
  decide +kernel

/-- Goal of hole 487 of the hub size 8 presentation. -/
def goal487 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56
    (.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons6 .pr59 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 487 of the hub size 8 presentation. -/
def hole487 : Script :=
  (.split .hat 0 5 false false (.hubcap (.one 4 2 (.one 5 3 (.one 6 2 (.one 7 3 (.two 0 1 4 (.two 2
    3 6 .nil))))))) (.split .hat 2 5 false false (.split .spoke 3 6 false false (.hubcap (.one 4 2
    (.one 5 3 (.one 6 3 (.one 7 3 (.two 0 3 7 (.two 1 2 2 .nil))))))) (.split .hat 4 5 true false
    .reducible (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 3 3 (.one 4 2 (.one 5 3 (.one
    6 3 (.one 7 3 (.two 1 2 3 .nil)))))))) (.split .hat 4 6 false false (.hubcap (.one 4 2 (.one 5
    3 (.one 6 3 (.one 7 3 (.two 0 3 6 (.two 1 2 3 .nil))))))) (.hubcap (.one 3 3 (.one 4 2 (.one 5
    3 (.one 6 3 (.one 7 3 (.two 0 1 4 (.two 0 2 6 (.two 1 2 3 .nil))))))))))))) (.split .fan1 2 6
    true false .reducible (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 2
    (.one 3 3 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 3 .nil))))))))) (.split .hat 4 5 true false
    .reducible (.split .hat 1 5 true false (.hubcap (.one 0 3 (.one 1 1 (.one 4 2 (.one 5 3 (.one 6
    3 (.one 7 3 (.two 2 3 5 .nil)))))))) (.split .hat 4 6 false false (.hubcap (.one 0 3 (.one 1 1
    (.one 2 3 (.one 3 2 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 3 .nil))))))))) (.hubcap (.one 1 1
    (.one 3 3 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 3 (.two 0 2 5 .nil)))))))))))))))

theorem hole487_ok :
    checkScript theRedpart theDruleFork [] c2holes goal487.1 goal487.2.1 goal487.2.2 hole487 =
      true := by
  decide +kernel

/-- Goal of hole 488 of the hub size 8 presentation. -/
def goal488 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 488 of the hub size 8 presentation. -/
def hole488 : Script :=
  (.split .hat 0 5 true false .reducible (.split .spoke 3 6 false false (.split .hat 1 5 false
    false (.hubcap (.one 4 2 (.one 7 3 (.two 0 1 5 (.two 2 3 5 (.two 5 6 5 .nil)))))) (.split .hat
    2 5 false false (.hubcap (.one 0 3 (.one 3 4 (.one 4 2 (.one 7 3 (.two 1 2 3 (.two 5 6 5
    .nil))))))) (.hubcap (.one 0 3 (.one 1 3 (.one 2 1 (.one 3 3 (.one 4 2 (.one 7 3 (.two 5 6 5
    .nil)))))))))) (.split .hat 4 5 true false .reducible (.split .hat 1 6 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 3 (.one 3 3 (.one 4 2 (.one 7 3 (.two 5 6 5 .nil)))))))) (.split
    .hat 1 5 false false (.hubcap (.one 4 2 (.one 7 3 (.two 0 1 5 (.two 2 3 5 (.two 5 6 5
    .nil)))))) (.split .hat 3 5 true false .reducible (.split .hat 2 5 false false (.hubcap (.one 0
    3 (.one 1 2 (.one 2 3 (.one 3 2 (.one 4 2 (.one 7 3 (.two 5 6 5 .nil)))))))) (.hubcap (.one 0 3
    (.one 1 3 (.one 4 2 (.one 7 3 (.two 2 3 4 (.two 5 6 5 .nil))))))))))))))

theorem hole488_ok :
    checkScript theRedpart theDruleFork [] c2holes goal488.1 goal488.2.1 goal488.2.2 hole488 =
      true := by
  decide +kernel

/-- Goal of hole 489 of the hub size 8 presentation. -/
def goal489 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 489 of the hub size 8 presentation. -/
def hole489 : Script :=
  (.similar 0 4 true)

theorem hole489_ok :
    checkScript theRedpart theDruleFork [] c2holes goal489.1 goal489.2.1 goal489.2.2 hole489 =
      true := by
  decide +kernel

/-- Goal of hole 490 of the hub size 8 presentation. -/
def goal490 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 490 of the hub size 8 presentation. -/
def hole490 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 3 (.two 2 3 4 .nil))))))))

theorem hole490_ok :
    checkScript theRedpart theDruleFork [] c2holes goal490.1 goal490.2.1 goal490.2.2 hole490 =
      true := by
  decide +kernel

/-- Goal of hole 491 of the hub size 8 presentation. -/
def goal491 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 491 of the hub size 8 presentation. -/
def hole491 : Script :=
  (.hubcap (.one 2 0 (.one 3 2 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 3 (.two 0 1 4 .nil))))))))

theorem hole491_ok :
    checkScript theRedpart theDruleFork [] c2holes goal491.1 goal491.2.1 goal491.2.2 hole491 =
      true := by
  decide +kernel

/-- Goal of hole 492 of the hub size 8 presentation. -/
def goal492 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 492 of the hub size 8 presentation. -/
def hole492 : Script :=
  (.hubcap (.one 0 3 (.one 3 0 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 3 (.two 1 2 3 .nil))))))))

theorem hole492_ok :
    checkScript theRedpart theDruleFork [] c2holes goal492.1 goal492.2.1 goal492.2.2 hole492 =
      true := by
  decide +kernel

/-- Goal of hole 493 of the hub size 8 presentation. -/
def goal493 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 493 of the hub size 8 presentation. -/
def hole493 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 3 (.two 2 3 4 .nil))))))))

theorem hole493_ok :
    checkScript theRedpart theDruleFork [] c2holes goal493.1 goal493.2.1 goal493.2.2 hole493 =
      true := by
  decide +kernel

/-- Goal of hole 494 of the hub size 8 presentation. -/
def goal494 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 494 of the hub size 8 presentation. -/
def hole494 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 3 (.two 1 3 4 .nil))))))))

theorem hole494_ok :
    checkScript theRedpart theDruleFork [] c2holes goal494.1 goal494.2.1 goal494.2.2 hole494 =
      true := by
  decide +kernel

/-- Goal of hole 495 of the hub size 8 presentation. -/
def goal495 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 495 of the hub size 8 presentation. -/
def hole495 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 3 (.two 2 3 3 .nil))))))))

theorem hole495_ok :
    checkScript theRedpart theDruleFork [] c2holes goal495.1 goal495.2.1 goal495.2.2 hole495 =
      true := by
  decide +kernel

/-- Goal of hole 496 of the hub size 8 presentation. -/
def goal496 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr79 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 496 of the hub size 8 presentation. -/
def hole496 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 0 (.one 3 3 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 3
    .nil)))))))))

theorem hole496_ok :
    checkScript theRedpart theDruleFork [] c2holes goal496.1 goal496.2.1 goal496.2.2 hole496 =
      true := by
  decide +kernel

/-- Goal of hole 497 of the hub size 8 presentation. -/
def goal497 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 497 of the hub size 8 presentation. -/
def hole497 : Script :=
  (.hubcap (.one 4 2 (.one 7 3 (.two 0 1 4 (.two 2 3 4 (.two 5 6 7 .nil))))))

theorem hole497_ok :
    checkScript theRedpart theDruleFork [] c2holes goal497.1 goal497.2.1 goal497.2.2 hole497 =
      true := by
  decide +kernel

/-- Goal of hole 498 of the hub size 8 presentation. -/
def goal498 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56
    (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons6 .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 498 of the hub size 8 presentation. -/
def hole498 : Script :=
  .reducible

theorem hole498_ok :
    checkScript theRedpart theDruleFork [] c2holes goal498.1 goal498.2.1 goal498.2.2 hole498 =
      true := by
  decide +kernel

/-- Goal of hole 499 of the hub size 8 presentation. -/
def goal499 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr55 .pr69 (.cons .pr66 .pr79 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 499 of the hub size 8 presentation. -/
def hole499 : Script :=
  (.hubcap (.one 0 3 (.one 4 3 (.one 6 3 (.one 7 3 (.two 1 2 3 (.two 3 5 5 .nil)))))))

theorem hole499_ok :
    checkScript theRedpart theDruleFork [] c2holes goal499.1 goal499.2.1 goal499.2.2 hole499 =
      true := by
  decide +kernel

/-- Goal of hole 500 of the hub size 8 presentation. -/
def goal500 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr55 .pr69 (.cons .pr66 .pr56 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 500 of the hub size 8 presentation. -/
def hole500 : Script :=
  (.hubcap (.one 4 3 (.one 7 2 (.two 0 1 4 (.two 2 3 4 (.two 5 6 7 .nil))))))

theorem hole500_ok :
    checkScript theRedpart theDruleFork [] c2holes goal500.1 goal500.2.1 goal500.2.2 hole500 =
      true := by
  decide +kernel

/-- Goal of hole 501 of the hub size 8 presentation. -/
def goal501 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr55 .pr69 (.cons .pr66 .pr56 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 501 of the hub size 8 presentation. -/
def hole501 : Script :=
  (.split .fan1 6 5 true false .reducible (.split .hat 2 5 true false (.hubcap (.one 4 3 (.one 5 4
    (.one 6 4 (.one 7 3 (.two 0 2 3 (.two 1 3 3 .nil))))))) (.split .hat 1 6 false false (.hubcap
    (.one 0 1 (.one 1 2 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 3 (.two 2 3 3 .nil)))))))) (.split
    .hat 1 5 true false (.hubcap (.one 4 3 (.one 7 3 (.two 0 3 5 (.two 1 2 2 (.two 5 6 7 .nil))))))
    (.split .hat 3 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 3 (.one 5
    4 (.one 6 4 (.one 7 3 .nil))))))))) (.hubcap (.one 0 2 (.one 1 2 (.one 4 3 (.one 7 3 (.two 2 3
    3 (.two 5 6 7 .nil))))))))))))

theorem hole501_ok :
    checkScript theRedpart theDruleFork [] c2holes goal501.1 goal501.2.1 goal501.2.2 hole501 =
      true := by
  decide +kernel

/-- Goal of hole 502 of the hub size 8 presentation. -/
def goal502 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 502 of the hub size 8 presentation. -/
def hole502 : Script :=
  .reducible

theorem hole502_ok :
    checkScript theRedpart theDruleFork [] c2holes goal502.1 goal502.2.1 goal502.2.2 hole502 =
      true := by
  decide +kernel

/-- Goal of hole 503 of the hub size 8 presentation. -/
def goal503 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 503 of the hub size 8 presentation. -/
def hole503 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 4 3 (.one 7 3 (.two 2 3 5 (.two 5 6 7 .nil)))))))

theorem hole503_ok :
    checkScript theRedpart theDruleFork [] c2holes goal503.1 goal503.2.1 goal503.2.2 hole503 =
      true := by
  decide +kernel

/-- Goal of hole 504 of the hub size 8 presentation. -/
def goal504 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 504 of the hub size 8 presentation. -/
def hole504 : Script :=
  (.hubcap (.one 0 2 (.one 7 3 (.two 1 4 4 (.two 2 3 4 (.two 5 6 7 .nil))))))

theorem hole504_ok :
    checkScript theRedpart theDruleFork [] c2holes goal504.1 goal504.2.1 goal504.2.2 hole504 =
      true := by
  decide +kernel

/-- Goal of hole 505 of the hub size 8 presentation. -/
def goal505 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 (.cons .pr66 .pr59
    (.cons .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 505 of the hub size 8 presentation. -/
def hole505 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 3 2 (.one 4 3 (.one 7 3 (.two 5 6 7 .nil))))))))

theorem hole505_ok :
    checkScript theRedpart theDruleFork [] c2holes goal505.1 goal505.2.1 goal505.2.2 hole505 =
      true := by
  decide +kernel

/-- Goal of hole 506 of the hub size 8 presentation. -/
def goal506 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr59
    (.cons .pr55 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 506 of the hub size 8 presentation. -/
def hole506 : Script :=
  (.hubcap (.one 4 2 (.one 7 3 (.two 0 1 4 (.two 2 3 5 (.two 5 6 6 .nil))))))

theorem hole506_ok :
    checkScript theRedpart theDruleFork [] c2holes goal506.1 goal506.2.1 goal506.2.2 hole506 =
      true := by
  decide +kernel

/-- Goal of hole 507 of the hub size 8 presentation. -/
def goal507 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56
    (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons6 .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr59
    (.cons .pr55 .pr69 (.cons6 .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 507 of the hub size 8 presentation. -/
def hole507 : Script :=
  .reducible

theorem hole507_ok :
    checkScript theRedpart theDruleFork [] c2holes goal507.1 goal507.2.1 goal507.2.2 hole507 =
      true := by
  decide +kernel

/-- Goal of hole 508 of the hub size 8 presentation. -/
def goal508 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr79
    (.cons .pr55 .pr69 (.cons6 .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 508 of the hub size 8 presentation. -/
def hole508 : Script :=
  (.hubcap (.one 3 2 (.one 4 3 (.one 7 3 (.two 5 6 7 (.two 0 1 4 (.two 0 2 4 (.two 1 2 3
    .nil))))))))

theorem hole508_ok :
    checkScript theRedpart theDruleFork [] c2holes goal508.1 goal508.2.1 goal508.2.2 hole508 =
      true := by
  decide +kernel

/-- Goal of hole 509 of the hub size 8 presentation. -/
def goal509 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr56
    (.cons .pr55 .pr69 (.cons6 .pr55 .pr69 (.cons .pr66 .pr79 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 509 of the hub size 8 presentation. -/
def hole509 : Script :=
  (.hubcap (.one 0 3 (.one 4 3 (.one 5 2 (.one 7 3 (.two 1 6 4 (.two 2 3 5 .nil)))))))

theorem hole509_ok :
    checkScript theRedpart theDruleFork [] c2holes goal509.1 goal509.2.1 goal509.2.2 hole509 =
      true := by
  decide +kernel

/-- Goal of hole 510 of the hub size 8 presentation. -/
def goal510 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr56
    (.cons .pr55 .pr69 (.cons6 .pr55 .pr69 (.cons .pr66 .pr56 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 510 of the hub size 8 presentation. -/
def hole510 : Script :=
  (.split .hat 7 5 false false (.hubcap (.one 4 3 (.one 7 2 (.two 0 1 4 (.two 2 3 5 (.two 5 6 6
    .nil)))))) (.split .fan1 6 5 true false .reducible (.split .hat 1 5 false false (.split .spoke
    2 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 4 3 (.one 7 3 (.two 2 3 5 (.two 5 6 7
    .nil))))))) (.split .hat 3 5 true false .reducible (.split .hat 2 5 false false (.hubcap (.one
    0 2 (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 3 .nil))))))))) (.split
    .hat 4 6 false false (.hubcap (.one 4 3 (.one 7 3 (.two 0 1 3 (.two 2 3 4 (.two 5 6 7
    .nil)))))) (.split .fan1 2 5 true false .reducible (.split .fan1 3 5 true false .reducible
    (.split .hat 1 6 false false (.hubcap (.one 0 1 (.one 1 1 (.one 4 3 (.one 7 3 (.two 2 3 5 (.two
    5 6 7 .nil))))))) (.split .hat 0 5 false false (.hubcap (.one 0 1 (.one 1 1 (.one 2 3 (.one 3 3
    (.one 4 3 (.one 7 3 (.two 5 6 6 .nil)))))))) (.split .fan1 0 5 true false .reducible (.split
    .fan1 5 6 true false .reducible (.split .fan1 0 6 true false (.hubcap (.one 0 1 (.one 1 1 (.one
    4 3 (.one 7 3 (.two 2 3 5 (.two 5 6 7 .nil))))))) (.split .fan1 1 5 false false (.hubcap (.one
    0 2 (.one 1 1 (.one 4 3 (.one 7 3 (.two 2 3 4 (.two 5 6 7 .nil))))))) (.hubcap (.one 0 1 (.one
    1 1 (.one 4 3 (.one 7 3 (.two 2 3 5 (.two 5 6 7 .nil))))))))))))))))))) (.split .hat 0 5 true
    false .reducible (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 4 3 (.one 7
    3 (.two 2 3 5 (.two 5 6 6 .nil))))))) (.hubcap (.one 0 2 (.one 1 2 (.one 4 3 (.one 7 3 (.two 2
    3 4 (.two 5 6 6 .nil))))))))))))

theorem hole510_ok :
    checkScript theRedpart theDruleFork [] c2holes goal510.1 goal510.2.1 goal510.2.2 hole510 =
      true := by
  decide +kernel

/-- Goal of hole 511 of the hub size 8 presentation. -/
def goal511 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 511 of the hub size 8 presentation. -/
def hole511 : Script :=
  (.similar 0 4 true)

theorem hole511_ok :
    checkScript theRedpart theDruleFork [] c2holes goal511.1 goal511.2.1 goal511.2.2 hole511 =
      true := by
  decide +kernel

/-- Goal of hole 512 of the hub size 8 presentation. -/
def goal512 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr55
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 512 of the hub size 8 presentation. -/
def hole512 : Script :=
  .reducible

theorem hole512_ok :
    checkScript theRedpart theDruleFork [] c2holes goal512.1 goal512.2.1 goal512.2.2 hole512 =
      true := by
  decide +kernel

/-- Goal of hole 513 of the hub size 8 presentation. -/
def goal513 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 513 of the hub size 8 presentation. -/
def hole513 : Script :=
  .reducible

theorem hole513_ok :
    checkScript theRedpart theDruleFork [] c2holes goal513.1 goal513.2.1 goal513.2.2 hole513 =
      true := by
  decide +kernel

/-- Goal of hole 514 of the hub size 8 presentation. -/
def goal514 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr66 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 514 of the hub size 8 presentation. -/
def hole514 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 3 (.one 7 3 (.two 5 6 6 .nil))))))))

theorem hole514_ok :
    checkScript theRedpart theDruleFork [] c2holes goal514.1 goal514.2.1 goal514.2.2 hole514 =
      true := by
  decide +kernel

/-- Goal of hole 515 of the hub size 8 presentation. -/
def goal515 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr66 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr66 .pr59 (.cons .pr66 .pr79 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 515 of the hub size 8 presentation. -/
def hole515 : Script :=
  (.hubcap (.one 4 3 (.one 5 2 (.one 6 2 (.one 7 3 (.two 0 1 5 (.two 2 3 5 .nil)))))))

theorem hole515_ok :
    checkScript theRedpart theDruleFork [] c2holes goal515.1 goal515.2.1 goal515.2.2 hole515 =
      true := by
  decide +kernel

/-- Goal of hole 516 of the hub size 8 presentation. -/
def goal516 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr66 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr69
    (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 516 of the hub size 8 presentation. -/
def hole516 : Script :=
  (.split .fan1 0 5 true false (.hubcap (.one 0 1 (.one 3 3 (.one 4 3 (.one 7 3 (.two 1 2 4 (.two 5
    6 6 .nil))))))) (.split .fan1 3 5 true false (.hubcap (.one 0 3 (.one 3 1 (.one 4 3 (.one 7 3
    (.two 1 2 4 (.two 5 6 6 .nil))))))) (.split .hat 1 5 true true (.split .spoke 1 6 true false
    .reducible (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 2
    (.one 4 3 (.one 7 3 (.two 5 6 6 .nil)))))))) (.hubcap (.one 0 2 (.one 1 3 (.one 4 3 (.one 7 3
    (.two 2 3 3 (.two 5 6 6 .nil))))))))) (.split .hat 3 5 true false (.similar 0 4 true) (.split
    .spoke 2 6 false false (.hubcap (.one 4 3 (.one 7 3 (.two 0 1 3 (.two 2 3 5 (.two 5 6 6
    .nil)))))) (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.one 7 3 (.two 1 4 6 (.two 2 3 3
    (.two 5 6 6 .nil)))))) (.split .hat 1 6 false false (.hubcap (.one 0 2 (.one 4 3 (.one 7 3
    (.two 5 6 6 (.two 1 2 4 (.two 1 3 4 (.two 2 3 5 .nil)))))))) (.split .fan1 1 5 true false
    .reducible (.split .hat 3 6 false false (.hubcap (.one 2 1 (.one 3 2 (.one 4 3 (.one 7 3 (.two
    0 1 5 (.two 5 6 6 .nil))))))) (.hubcap (.one 4 3 (.one 7 3 (.two 0 1 4 (.two 2 3 4 (.two 5 6 6
    .nil)))))))))))))))

theorem hole516_ok :
    checkScript theRedpart theDruleFork [] c2holes goal516.1 goal516.2.1 goal516.2.2 hole516 =
      true := by
  decide +kernel

/-- Goal of hole 517 of the hub size 8 presentation. -/
def goal517 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 517 of the hub size 8 presentation. -/
def hole517 : Script :=
  (.similar 0 3 false)

theorem hole517_ok :
    checkScript theRedpart theDruleFork [] c2holes goal517.1 goal517.2.1 goal517.2.2 hole517 =
      true := by
  decide +kernel

/-- Goal of hole 518 of the hub size 8 presentation. -/
def goal518 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr99 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 518 of the hub size 8 presentation. -/
def hole518 : Script :=
  (.hubcapCut (.one 0 0 (.two 1 5 5 (.two 3 7 5 (.two 2 4 6 (.two 2 6 9 (.two 4 6 6 .nil))))))
    [.leaf, .leaf, .leaf, (.node (.hole 98) (.node (.hole 99) (.node (.hole 100) (.node (.hole 101)
    (.node (.hole 102) (.node (.hole 103) (.node (.hole 104) (.node (.hole 105) (.node (.hole 106)
    (.node (.hole 107) (.node (.hole 108) (.node (.hole 109) (.node (.hole 110) (.node (.hole 111)
    (.node (.hole 112) (.node (.hole 113) (.node (.hole 114) (.hole 115)))))))))))))))))), (.node
    (.hole 116) (.node (.hole 117) (.node (.hole 118) (.node (.hole 119) (.node (.hole 120) (.node
    (.hole 121) (.node (.hole 122) (.node (.hole 123) (.node (.hole 124) (.node (.hole 125) (.node
    (.hole 126) (.node (.hole 127) (.node (.hole 128) (.node (.hole 129) (.node (.hole 130) (.node
    (.hole 131) (.node (.hole 132) (.hole 133)))))))))))))))))), (.node (.hole 134) (.node (.hole
    135) (.node (.hole 136) (.node (.hole 137) (.node (.hole 138) (.node (.hole 139) (.node (.hole
    140) (.node (.hole 141) (.node (.hole 142) (.node (.hole 143) (.node (.hole 144) (.node (.hole
    145) (.node (.hole 146) (.node (.hole 147) (.node (.hole 148) (.node (.hole 149) (.node (.hole
    150) (.hole 151))))))))))))))))))])

theorem hole518_ok :
    checkScript theRedpart theDruleFork [] c2holes goal518.1 goal518.2.1 goal518.2.2 hole518 =
      true := by
  decide +kernel

/-- Goal of hole 519 of the hub size 8 presentation. -/
def goal519 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 519 of the hub size 8 presentation. -/
def hole519 : Script :=
  (.hubcap (.one 0 5 (.one 1 3 (.one 2 1 (.one 3 2 (.one 4 4 (.one 5 2 (.two 6 7 3 .nil))))))))

theorem hole519_ok :
    checkScript theRedpart theDruleFork [] c2holes goal519.1 goal519.2.1 goal519.2.2 hole519 =
      true := by
  decide +kernel

/-- Goal of hole 520 of the hub size 8 presentation. -/
def goal520 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 520 of the hub size 8 presentation. -/
def hole520 : Script :=
  (.hubcapCut (.one 0 4 (.one 1 2 (.one 2 0 (.one 5 3 (.two 3 7 5 (.two 4 6 6 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, .leaf, (.node (.hole 152) (.node (.hole 153) (.node (.hole 154) (.node
    (.hole 155) (.node (.hole 156) (.node (.hole 157) (.node (.hole 158) (.node (.hole 159) (.node
    (.hole 160) (.node (.hole 161) (.node (.hole 162) (.node (.hole 163) (.node (.hole 164) (.node
    (.hole 165) (.node (.hole 166) (.node (.hole 167) (.node (.hole 168) (.hole
    169))))))))))))))))))])

theorem hole520_ok :
    checkScript theRedpart theDruleFork [] c2holes goal520.1 goal520.2.1 goal520.2.2 hole520 =
      true := by
  decide +kernel

/-- Goal of hole 521 of the hub size 8 presentation. -/
def goal521 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 521 of the hub size 8 presentation. -/
def hole521 : Script :=
  (.split .spoke 2 6 true false (.hubcap (.one 0 1 (.one 1 3 (.one 2 5 (.one 5 2 (.one 6 4 (.one 7
    2 (.two 3 4 3 .nil)))))))) (.split .spoke 4 8 false false (.hubcapCut (.one 1 2 (.one 2 4 (.one
    3 2 (.one 4 0 (.one 5 3 (.one 7 3 (.two 0 6 6 .nil))))))) [.leaf, .leaf, .leaf, .leaf, .leaf,
    .leaf, (.node (.hole 170) (.node (.hole 171) (.node (.hole 172) (.node (.hole 173) (.node
    (.hole 174) (.node (.hole 175) (.node (.hole 176) (.node (.hole 177) (.node (.hole 178) (.node
    (.hole 179) (.node (.hole 180) (.node (.hole 181) (.node (.hole 182) (.node (.hole 183) (.hole
    184)))))))))))))))]) (.split .spoke 4 6 true false (.hubcap (.one 0 4 (.one 1 2 (.one 2 1 (.one
    3 3 (.one 4 5 (.one 7 2 (.two 5 6 3 .nil)))))))) (.split .spoke 6 6 false false (.hubcapCut
    (.one 1 2 (.one 3 2 (.one 5 2 (.one 7 2 (.two 0 2 6 (.two 4 6 6 .nil)))))) [.leaf, .leaf,
    .leaf, .leaf, (.node (.hole 185) (.node (.hole 186) (.node (.hole 187) (.node (.hole 188)
    (.node (.hole 189) (.node (.hole 190) (.node (.hole 191) (.node (.hole 192) (.node (.hole 193)
    (.node (.hole 194) (.node (.hole 195) (.node (.hole 196) (.node (.hole 197) (.hole
    198)))))))))))))), (.node (.hole 199) (.node (.hole 200) (.node (.hole 201) (.node (.hole 202)
    (.node (.hole 203) (.node (.hole 204) (.node (.hole 205) (.node (.hole 206) (.node (.hole 207)
    (.node (.hole 208) (.node (.hole 209) (.node (.hole 210) (.node (.hole 211) (.hole
    212))))))))))))))]) (.hubcap (.one 0 1 (.one 1 2 (.one 2 4 (.one 3 2 (.one 6 5 (.one 7 3 (.two
    4 5 3 .nil))))))))))))

theorem hole521_ok :
    checkScript theRedpart theDruleFork [] c2holes goal521.1 goal521.2.1 goal521.2.2 hole521 =
      true := by
  decide +kernel

/-- Goal of hole 522 of the hub size 8 presentation. -/
def goal522 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 522 of the hub size 8 presentation. -/
def hole522 : Script :=
  (.hubcapCut (.one 0 0 (.one 5 3 (.two 1 2 5 (.two 3 7 6 (.two 4 6 6 .nil))))) [.leaf, .leaf,
    .leaf, .leaf, (.node (.hole 213) (.node (.hole 214) (.node (.hole 215) (.node (.hole 216)
    (.node (.hole 217) (.node (.hole 218) (.node (.hole 219) (.node (.hole 220) (.node (.hole 221)
    (.node (.hole 222) (.node (.hole 223) (.node (.hole 224) (.node (.hole 225) (.node (.hole 226)
    (.node (.hole 227) (.node (.hole 228) (.node (.hole 229) (.hole 230))))))))))))))))))])

theorem hole522_ok :
    checkScript theRedpart theDruleFork [] c2holes goal522.1 goal522.2.1 goal522.2.2 hole522 =
      true := by
  decide +kernel

/-- Goal of hole 523 of the hub size 8 presentation. -/
def goal523 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 523 of the hub size 8 presentation. -/
def hole523 : Script :=
  (.hubcapCut (.one 2 0 (.one 5 3 (.two 0 1 5 (.two 3 7 6 (.two 4 6 6 .nil))))) [.leaf, .leaf,
    .leaf, .leaf, (.node (.hole 231) (.node (.hole 232) (.node (.hole 233) (.node (.hole 234)
    (.node (.hole 235) (.node (.hole 236) (.node (.hole 237) (.node (.hole 238) (.node (.hole 239)
    (.node (.hole 240) (.node (.hole 241) (.node (.hole 242) (.node (.hole 243) (.node (.hole 244)
    (.node (.hole 245) (.node (.hole 246) (.node (.hole 247) (.hole 248))))))))))))))))))])

theorem hole523_ok :
    checkScript theRedpart theDruleFork [] c2holes goal523.1 goal523.2.1 goal523.2.2 hole523 =
      true := by
  decide +kernel

/-- Goal of hole 524 of the hub size 8 presentation. -/
def goal524 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 524 of the hub size 8 presentation. -/
def hole524 : Script :=
  .reducible

theorem hole524_ok :
    checkScript theRedpart theDruleFork [] c2holes goal524.1 goal524.2.1 goal524.2.2 hole524 =
      true := by
  decide +kernel

/-- Goal of hole 525 of the hub size 8 presentation. -/
def goal525 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 525 of the hub size 8 presentation. -/
def hole525 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 3 (.one 4 5 (.two 3 7 6 (.two 5 6 3 .nil)))))))

theorem hole525_ok :
    checkScript theRedpart theDruleFork [] c2holes goal525.1 goal525.2.1 goal525.2.2 hole525 =
      true := by
  decide +kernel

/-- Goal of hole 526 of the hub size 8 presentation. -/
def goal526 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr69 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 526 of the hub size 8 presentation. -/
def hole526 : Script :=
  (.hubcap (.one 4 4 (.two 0 1 5 (.two 5 6 3 (.two 2 3 6 (.two 2 7 6 (.two 3 7 5 .nil)))))))

theorem hole526_ok :
    checkScript theRedpart theDruleFork [] c2holes goal526.1 goal526.2.1 goal526.2.2 hole526 =
      true := by
  decide +kernel

/-- Goal of hole 527 of the hub size 8 presentation. -/
def goal527 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons6 .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 527 of the hub size 8 presentation. -/
def hole527 : Script :=
  .reducible

theorem hole527_ok :
    checkScript theRedpart theDruleFork [] c2holes goal527.1 goal527.2.1 goal527.2.2 hole527 =
      true := by
  decide +kernel

/-- Goal of hole 528 of the hub size 8 presentation. -/
def goal528 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr79 (.cons6 .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 528 of the hub size 8 presentation. -/
def hole528 : Script :=
  (.hubcap (.one 3 3 (.one 4 5 (.two 0 1 5 (.two 2 7 4 (.two 5 6 3 .nil))))))

theorem hole528_ok :
    checkScript theRedpart theDruleFork [] c2holes goal528.1 goal528.2.1 goal528.2.2 hole528 =
      true := by
  decide +kernel

/-- Goal of hole 529 of the hub size 8 presentation. -/
def goal529 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr56 (.cons6 .pr55 .pr69 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 529 of the hub size 8 presentation. -/
def hole529 : Script :=
  (.hubcapCut (.one 4 4 (.one 5 2 (.one 6 1 (.two 3 7 6 (.two 0 1 5 (.two 0 2 6 (.two 1 2 4
    .nil))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 249) (.node (.hole 250) (.node
    (.hole 251) (.node (.hole 252) (.node (.hole 253) (.node (.hole 254) (.node (.hole 255) (.hole
    256)))))))), .leaf])

theorem hole529_ok :
    checkScript theRedpart theDruleFork [] c2holes goal529.1 goal529.2.1 goal529.2.2 hole529 =
      true := by
  decide +kernel

/-- Goal of hole 530 of the hub size 8 presentation. -/
def goal530 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr56 (.cons6 .pr55 .pr66 (.cons .pr55 .pr55 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr56 (.cons6 .pr55 .pr66 (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 530 of the hub size 8 presentation. -/
def hole530 : Script :=
  .reducible

theorem hole530_ok :
    checkScript theRedpart theDruleFork [] c2holes goal530.1 goal530.2.1 goal530.2.2 hole530 =
      true := by
  decide +kernel

/-- Goal of hole 531 of the hub size 8 presentation. -/
def goal531 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr56 (.cons6 .pr55 .pr79 (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 531 of the hub size 8 presentation. -/
def hole531 : Script :=
  (.hubcap (.one 4 5 (.one 5 3 (.one 6 0 (.one 7 2 (.two 0 3 6 (.two 1 2 4 .nil)))))))

theorem hole531_ok :
    checkScript theRedpart theDruleFork [] c2holes goal531.1 goal531.2.1 goal531.2.2 hole531 =
      true := by
  decide +kernel

/-- The goals of the holes of part 13. -/
def part13Holes : List ScriptGoal :=
  [goal476, goal477, goal478, goal479, goal480, goal481, goal482, goal483, goal484, goal485,
    goal486, goal487, goal488, goal489, goal490, goal491, goal492, goal493, goal494, goal495,
    goal496, goal497, goal498, goal499, goal500, goal501, goal502, goal503, goal504, goal505,
    goal506, goal507, goal508, goal509, goal510, goal511, goal512, goal513, goal514, goal515,
    goal516, goal517, goal518, goal519, goal520, goal521, goal522, goal523, goal524, goal525,
    goal526, goal527, goal528, goal529, goal530, goal531]

theorem part13Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part13Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole476_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole477_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole478_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole479_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole480_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole481_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole482_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole483_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole484_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole485_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole486_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole487_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole488_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole489_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole490_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole491_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole492_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole493_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole494_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole495_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole496_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole497_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole498_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole499_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole500_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole501_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole502_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole503_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole504_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole505_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole506_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole507_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole508_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole509_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole510_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole511_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole512_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole513_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole514_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole515_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole516_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole517_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole518_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole519_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole520_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole521_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole522_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole523_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole524_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole525_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole526_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole527_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole528_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole529_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole530_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole531_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
