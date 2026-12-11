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
# Presentation for hub size 7, part 10

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 343 of the hub size 7 presentation. -/
def goal343 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr69
    (.cons7 .pr59 .pr69 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr77 .pr69 .nil))))))))

/-- Hole 343 of the hub size 7 presentation. -/
def hole343 : Script :=
  (.split .spoke 1 7 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.two 3 4 2 (.two 5 6 3
    .nil)))))) (.split .hat 1 5 true false (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.two 3 4 2 (.two
    5 6 1 .nil)))))) (.split .hat 1 6 true false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.two 3 4 2
    (.two 5 6 2 .nil)))))) (.split .hat 2 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2
    (.one 3 2 (.one 4 1 (.two 5 6 3 .nil))))))) (.split .hat 3 5 false false (.hubcap (.one 0 2
    (.one 1 1 (.one 2 2 (.one 3 1 (.one 4 1 (.two 5 6 3 .nil))))))) (.split .hat 4 6 false false
    (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 1 (.one 4 0 (.two 5 6 3 .nil))))))) (.split .hat
    5 6 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 2 (.one 4 0 (.one 5 0 (.two 1 6 4
    .nil))))))) (.split .fan1 5 5 true false .reducible (.split .hat 6 6 false false (.hubcap (.one
    0 2 (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 0 (.two 5 6 2 .nil))))))) (.split .hat 0 5 false
    false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 0 (.one 5 1 (.one 6 1
    .nil)))))))) (.hubcap (.one 0 2 (.one 2 2 (.one 3 2 (.one 4 0 (.one 5 0 (.two 1 6 4
    .nil)))))))))))))))))

theorem hole343_ok :
    checkScript theRedpart theDruleFork [] c2holes goal343.1 goal343.2.1 goal343.2.2 hole343 =
      true := by
  decide +kernel

/-- Goal of hole 344 of the hub size 7 presentation. -/
def goal344 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr55 (.cons7 .pr59 .pr69 .pr59 (.cons .pr66 .pr69 (.cons .pr66
    .pr69 (.cons .pr77 .pr69 .nil))))))))

/-- Hole 344 of the hub size 7 presentation. -/
def hole344 : Script :=
  (.split .hat 1 5 false false (.similar 0 4 true) (.split .spoke 1 7 false false (.hubcap (.one 0
    2 (.one 1 2 (.one 2 2 (.two 3 4 2 (.two 5 6 2 .nil)))))) (.hubcap (.one 0 2 (.one 1 4 (.one 2 2
    (.two 3 4 1 (.two 5 6 1 .nil))))))))

theorem hole344_ok :
    checkScript theRedpart theDruleFork [] c2holes goal344.1 goal344.2.1 goal344.2.2 hole344 =
      true := by
  decide +kernel

/-- Goal of hole 345 of the hub size 7 presentation. -/
def goal345 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons
    .pr69 .pr69 .nil))))))))

/-- Hole 345 of the hub size 7 presentation. -/
def hole345 : Script :=
  (.similar 0 4 true)

theorem hole345_ok :
    checkScript theRedpart theDruleFork [] c2holes goal345.1 goal345.2.1 goal345.2.2 hole345 =
      true := by
  decide +kernel

/-- Goal of hole 346 of the hub size 7 presentation. -/
def goal346 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons
    .pr69 .pr55 .nil))))))))

/-- Hole 346 of the hub size 7 presentation. -/
def hole346 : Script :=
  (.hubcap (.one 0 2 (.one 5 0 (.one 6 0 (.two 1 2 3 (.two 3 4 5 .nil))))))

theorem hole346_ok :
    checkScript theRedpart theDruleFork [] c2holes goal346.1 goal346.2.1 goal346.2.2 hole346 =
      true := by
  decide +kernel

/-- Goal of hole 347 of the hub size 7 presentation. -/
def goal347 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons
    .pr89 .pr55 .nil))))))))

/-- Hole 347 of the hub size 7 presentation. -/
def hole347 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 6 0 (.two 1 3 4 (.two 4 5 2 .nil))))))

theorem hole347_ok :
    checkScript theRedpart theDruleFork [] c2holes goal347.1 goal347.2.1 goal347.2.2 hole347 =
      true := by
  decide +kernel

/-- Goal of hole 348 of the hub size 7 presentation. -/
def goal348 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons
    .pr67 .pr55 .nil))))))))

/-- Hole 348 of the hub size 7 presentation. -/
def hole348 : Script :=
  (.split .spoke 6 6 true false (.hubcap (.one 2 2 (.one 3 0 (.one 4 0 (.two 0 1 3 (.two 5 6 5
    .nil)))))) (.split .spoke 3 7 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 0
    (.one 4 0 (.one 5 1 (.one 6 4 .nil)))))))) (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 0
    (.one 5 0 (.two 3 6 6 .nil)))))))))

theorem hole348_ok :
    checkScript theRedpart theDruleFork [] c2holes goal348.1 goal348.2.1 goal348.2.2 hole348 =
      true := by
  decide +kernel

/-- Goal of hole 349 of the hub size 7 presentation. -/
def goal349 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 349 of the hub size 7 presentation. -/
def hole349 : Script :=
  (.similar 0 5 false)

theorem hole349_ok :
    checkScript theRedpart theDruleFork [] c2holes goal349.1 goal349.2.1 goal349.2.2 hole349 =
      true := by
  decide +kernel

/-- Goal of hole 350 of the hub size 7 presentation. -/
def goal350 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 350 of the hub size 7 presentation. -/
def hole350 : Script :=
  (.similar 1 3 false)

theorem hole350_ok :
    checkScript theRedpart theDruleFork [] c2holes goal350.1 goal350.2.1 goal350.2.2 hole350 =
      true := by
  decide +kernel

/-- Goal of hole 351 of the hub size 7 presentation. -/
def goal351 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr59 (.cons .pr69 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 351 of the hub size 7 presentation. -/
def hole351 : Script :=
  (.hubcap (.one 0 2 (.one 3 2 (.one 5 0 (.two 1 2 2 (.two 4 6 4 .nil))))))

theorem hole351_ok :
    checkScript theRedpart theDruleFork [] c2holes goal351.1 goal351.2.1 goal351.2.2 hole351 =
      true := by
  decide +kernel

/-- Goal of hole 352 of the hub size 7 presentation. -/
def goal352 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr55 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr79 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 352 of the hub size 7 presentation. -/
def hole352 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 2 (.one 5 0 (.two 4 6 4 .nil)))))))

theorem hole352_ok :
    checkScript theRedpart theDruleFork [] c2holes goal352.1 goal352.2.1 goal352.2.2 hole352 =
      true := by
  decide +kernel

/-- Goal of hole 353 of the hub size 7 presentation. -/
def goal353 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr89 .pr59 .nil))))))))

/-- Hole 353 of the hub size 7 presentation. -/
def hole353 : Script :=
  (.hubcap (.one 0 2 (.one 1 (-1) (.one 2 3 (.one 5 0 (.one 6 0 (.two 3 4 6 .nil)))))))

theorem hole353_ok :
    checkScript theRedpart theDruleFork [] c2holes goal353.1 goal353.2.1 goal353.2.2 hole353 =
      true := by
  decide +kernel

/-- Goal of hole 354 of the hub size 7 presentation. -/
def goal354 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr69
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr66 .pr55 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 354 of the hub size 7 presentation. -/
def hole354 : Script :=
  (.hubcapCut (.one 0 2 (.one 1 (-1) (.one 2 2 (.one 3 2 (.one 5 0 (.two 4 6 4 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, .leaf, .leaf])

theorem hole354_ok :
    checkScript theRedpart theDruleFork [] c2holes goal354.1 goal354.2.1 goal354.2.2 hole354 =
      true := by
  decide +kernel

/-- Goal of hole 355 of the hub size 7 presentation. -/
def goal355 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr66 .pr55 (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 355 of the hub size 7 presentation. -/
def hole355 : Script :=
  (.hubcapCut (.one 0 2 (.one 1 (-2) (.one 2 3 (.one 3 3 (.one 5 0 (.two 4 6 4 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, .leaf, .leaf])

theorem hole355_ok :
    checkScript theRedpart theDruleFork [] c2holes goal355.1 goal355.2.1 goal355.2.2 hole355 =
      true := by
  decide +kernel

/-- Goal of hole 356 of the hub size 7 presentation. -/
def goal356 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr69 .pr55 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 356 of the hub size 7 presentation. -/
def hole356 : Script :=
  (.split .spoke 2 6 false false (.similar 0 3 true) .reducible)

theorem hole356_ok :
    checkScript theRedpart theDruleFork [] c2holes goal356.1 goal356.2.1 goal356.2.2 hole356 =
      true := by
  decide +kernel

/-- Goal of hole 357 of the hub size 7 presentation. -/
def goal357 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr79 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 357 of the hub size 7 presentation. -/
def hole357 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 2 (.one 5 0 (.two 4 6 4 .nil)))))))

theorem hole357_ok :
    checkScript theRedpart theDruleFork [] c2holes goal357.1 goal357.2.1 goal357.2.2 hole357 =
      true := by
  decide +kernel

/-- Goal of hole 358 of the hub size 7 presentation. -/
def goal358 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr66 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr89 .pr59 .nil))))))))

/-- Hole 358 of the hub size 7 presentation. -/
def hole358 : Script :=
  (.hubcap (.one 0 2 (.one 1 (-1) (.one 2 3 (.one 5 0 (.one 6 0 (.two 3 4 6 .nil)))))))

theorem hole358_ok :
    checkScript theRedpart theDruleFork [] c2holes goal358.1 goal358.2.1 goal358.2.2 hole358 =
      true := by
  decide +kernel

/-- Goal of hole 359 of the hub size 7 presentation. -/
def goal359 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr66 .pr69 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 359 of the hub size 7 presentation. -/
def hole359 : Script :=
  (.hubcap (.one 0 2 (.one 1 (-1) (.one 2 2 (.one 3 2 (.one 5 0 (.two 4 6 4 .nil)))))))

theorem hole359_ok :
    checkScript theRedpart theDruleFork [] c2holes goal359.1 goal359.2.1 goal359.2.2 hole359 =
      true := by
  decide +kernel

/-- Goal of hole 360 of the hub size 7 presentation. -/
def goal360 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr66 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 360 of the hub size 7 presentation. -/
def hole360 : Script :=
  (.hubcap (.one 0 2 (.one 1 (-2) (.one 2 3 (.one 3 3 (.one 5 0 (.two 4 6 4 .nil)))))))

theorem hole360_ok :
    checkScript theRedpart theDruleFork [] c2holes goal360.1 goal360.2.1 goal360.2.2 hole360 =
      true := by
  decide +kernel

/-- Goal of hole 361 of the hub size 7 presentation. -/
def goal361 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr69 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 361 of the hub size 7 presentation. -/
def hole361 : Script :=
  (.similar 0 3 true)

theorem hole361_ok :
    checkScript theRedpart theDruleFork [] c2holes goal361.1 goal361.2.1 goal361.2.2 hole361 =
      true := by
  decide +kernel

/-- Goal of hole 362 of the hub size 7 presentation. -/
def goal362 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr69 (.cons .pr55 .pr69
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 362 of the hub size 7 presentation. -/
def hole362 : Script :=
  (.hubcap (.one 0 2 (.one 3 2 (.one 5 0 (.two 1 2 2 (.two 4 6 4 .nil))))))

theorem hole362_ok :
    checkScript theRedpart theDruleFork [] c2holes goal362.1 goal362.2.1 goal362.2.2 hole362 =
      true := by
  decide +kernel

/-- Goal of hole 363 of the hub size 7 presentation. -/
def goal363 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56
    .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr67 .pr69 (.cons .pr55 .pr55
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 363 of the hub size 7 presentation. -/
def hole363 : Script :=
  (.split .spoke 2 6 true false .reducible (.split .hat 4 5 true false .reducible (.split .fan2 2 5
    true false .reducible (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.one 3 2 (.one 5 0 (.two 4 6 4
    .nil))))))))))

theorem hole363_ok :
    checkScript theRedpart theDruleFork [] c2holes goal363.1 goal363.2.1 goal363.2.2 hole363 =
      true := by
  decide +kernel

/-- Goal of hole 364 of the hub size 7 presentation. -/
def goal364 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr77 .pr69 (.cons .pr55 .pr55
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 364 of the hub size 7 presentation. -/
def hole364 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 2 (.one 5 0 (.two 4 6 4 .nil)))))))

theorem hole364_ok :
    checkScript theRedpart theDruleFork [] c2holes goal364.1 goal364.2.1 goal364.2.2 hole364 =
      true := by
  decide +kernel

/-- Goal of hole 365 of the hub size 7 presentation. -/
def goal365 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr69 (.cons .pr55 .pr55
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 365 of the hub size 7 presentation. -/
def hole365 : Script :=
  (.hubcap (.one 0 2 (.one 1 (-2) (.one 2 3 (.one 3 3 (.one 5 0 (.two 4 6 4 .nil)))))))

theorem hole365_ok :
    checkScript theRedpart theDruleFork [] c2holes goal365.1 goal365.2.1 goal365.2.2 hole365 =
      true := by
  decide +kernel

/-- Goal of hole 366 of the hub size 7 presentation. -/
def goal366 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr67 .pr55 (.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 366 of the hub size 7 presentation. -/
def hole366 : Script :=
  (.split .hat 3 5 false false (.similar 0 3 true) (.split .spoke 1 6 true true (.split .spoke 2 6
    true false .reducible (.split .hat 4 5 true false .reducible (.split .fan1 1 5 true false
    .reducible (.split .fan2 2 5 true false .reducible (.hubcap (.one 0 3 (.one 1 3 (.one 2 (-1)
    (.one 3 2 (.one 5 0 (.two 4 6 3 .nil))))))))))) (.split .spoke 2 6 true false (.similar 0 3
    true) (.split .hat 4 5 true false .reducible (.split .hat 0 5 true false .reducible (.split
    .fan1 1 5 true false .reducible (.split .fan2 2 5 true false .reducible (.hubcap (.one 0 2
    (.one 1 0 (.one 2 0 (.one 3 2 (.one 4 3 (.one 5 0 (.one 6 3 .nil)))))))))))))))

theorem hole366_ok :
    checkScript theRedpart theDruleFork [] c2holes goal366.1 goal366.2.1 goal366.2.2 hole366 =
      true := by
  decide +kernel

/-- Goal of hole 367 of the hub size 7 presentation. -/
def goal367 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 367 of the hub size 7 presentation. -/
def hole367 : Script :=
  (.hubcap (.one 2 0 (.one 3 2 (.two 0 4 2 (.two 1 5 3 (.two 1 6 5 (.two 5 6 5 .nil)))))))

theorem hole367_ok :
    checkScript theRedpart theDruleFork [] c2holes goal367.1 goal367.2.1 goal367.2.2 hole367 =
      true := by
  decide +kernel

/-- Goal of hole 368 of the hub size 7 presentation. -/
def goal368 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr55
    (.cons .pr79 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 368 of the hub size 7 presentation. -/
def hole368 : Script :=
  (.hubcap (.one 3 2 (.two 0 4 2 (.two 1 2 1 (.two 5 6 5 .nil)))))

theorem hole368_ok :
    checkScript theRedpart theDruleFork [] c2holes goal368.1 goal368.2.1 goal368.2.2 hole368 =
      true := by
  decide +kernel

/-- Goal of hole 369 of the hub size 7 presentation. -/
def goal369 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 369 of the hub size 7 presentation. -/
def hole369 : Script :=
  (.hubcap (.one 1 0 (.one 2 1 (.one 3 2 (.two 0 4 2 (.two 5 6 5 .nil))))))

theorem hole369_ok :
    checkScript theRedpart theDruleFork [] c2holes goal369.1 goal369.2.1 goal369.2.2 hole369 =
      true := by
  decide +kernel

/-- The goals of the holes of part 10. -/
def part10Holes : List ScriptGoal :=
  [goal343, goal344, goal345, goal346, goal347, goal348, goal349, goal350, goal351, goal352,
    goal353, goal354, goal355, goal356, goal357, goal358, goal359, goal360, goal361, goal362,
    goal363, goal364, goal365, goal366, goal367, goal368, goal369]

theorem part10Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part10Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole343_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole344_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole345_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole346_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole347_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole348_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole349_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole350_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole351_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole352_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole353_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole354_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole355_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole356_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole357_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole358_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole359_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole360_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole361_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole362_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole363_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole364_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole365_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole366_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole367_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole368_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole369_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
