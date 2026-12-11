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
# Presentation for hub size 8, part 10

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the presentation script for hub size 8, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Goal of hole 361 of the hub size 8 presentation. -/
def goal361 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr66 .pr56 (.cons .pr77 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr59 .pr66
    (.cons .pr66 .pr56 (.cons .pr77 .pr79 (.cons .pr66 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr56
    (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 361 of the hub size 8 presentation. -/
def hole361 : Script :=
  (.hubcap (.one 2 2 (.one 6 4 (.one 7 4 (.two 0 1 4 (.two 3 4 3 (.two 3 5 5 (.two 4 5 5
    .nil))))))))

theorem hole361_ok :
    checkScript theRedpart theDruleFork [] c2holes goal361.1 goal361.2.1 goal361.2.2 hole361 =
      true := by
  decide +kernel

/-- Goal of hole 362 of the hub size 8 presentation. -/
def goal362 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr59 .pr66
    (.cons .pr66 .pr56 (.cons .pr66 .pr79 (.cons .pr66 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr56
    (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 362 of the hub size 8 presentation. -/
def hole362 : Script :=
  (.split .hat 1 5 true false .reducible (.split .hat 0 5 true false .reducible (.split .spoke 5 6
    true false (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 3 (.one 6 4 (.one 7 4 (.two 4 5 4
    .nil)))))))) (.split .hat 4 5 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 2 (.one 7 4
    (.two 3 4 3 (.two 5 6 7 .nil))))))) (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 3 (.one 4 1
    (.one 5 3 (.one 6 4 (.one 7 4 .nil)))))))))))))

theorem hole362_ok :
    checkScript theRedpart theDruleFork [] c2holes goal362.1 goal362.2.1 goal362.2.2 hole362 =
      true := by
  decide +kernel

/-- Goal of hole 363 of the hub size 8 presentation. -/
def goal363 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr59 .pr79
    (.cons .pr66 .pr66 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 363 of the hub size 8 presentation. -/
def hole363 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 5 .nil)))))))

theorem hole363_ok :
    checkScript theRedpart theDruleFork [] c2holes goal363.1 goal363.2.1 goal363.2.2 hole363 =
      true := by
  decide +kernel

/-- Goal of hole 364 of the hub size 8 presentation. -/
def goal364 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr59 .pr79
    (.cons .pr66 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr79 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 364 of the hub size 8 presentation. -/
def hole364 : Script :=
  (.hubcap (.one 0 4 (.one 1 1 (.one 6 4 (.one 7 4 (.two 2 3 2 (.two 4 5 5 .nil)))))))

theorem hole364_ok :
    checkScript theRedpart theDruleFork [] c2holes goal364.1 goal364.2.1 goal364.2.2 hole364 =
      true := by
  decide +kernel

/-- Goal of hole 365 of the hub size 8 presentation. -/
def goal365 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons6 .pr59 .pr79 (.cons .pr66 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons6 .pr56
    .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr59
    .pr79 (.cons .pr66 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons6 .pr56 .pr55 (.cons .pr67
    .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 365 of the hub size 8 presentation. -/
def hole365 : Script :=
  (.hubcap (.one 0 4 (.one 1 1 (.one 6 4 (.one 7 4 (.two 2 5 4 (.two 3 4 3 .nil)))))))

theorem hole365_ok :
    checkScript theRedpart theDruleFork [] c2holes goal365.1 goal365.2.1 goal365.2.2 hole365 =
      true := by
  decide +kernel

/-- Goal of hole 366 of the hub size 8 presentation. -/
def goal366 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr59 .pr79
    (.cons .pr66 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons6 .pr56 .pr69 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 366 of the hub size 8 presentation. -/
def hole366 : Script :=
  (.split .spoke 3 6 false false (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 1 1 (.one
    2 0 (.one 3 2 (.one 4 2 (.one 7 4 (.two 5 6 7 .nil)))))))) (.split .spoke 5 6 false false
    (.hubcap (.one 0 4 (.one 1 1 (.one 2 0 (.one 3 4 (.one 4 0 (.one 7 4 (.two 5 6 7 .nil))))))))
    (.hubcap (.one 0 4 (.one 1 1 (.one 2 0 (.one 7 4 (.two 3 6 7 (.two 4 5 4 .nil))))))))) (.split
    .hat 4 5 true false (.hubcap (.one 0 4 (.one 1 1 (.one 3 1 (.one 7 4 (.two 2 4 4 (.two 5 6 6
    .nil))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 4 (.one 1 1 (.one 2 2 (.one 7 4
    (.two 3 4 2 (.two 5 6 7 .nil))))))) (.hubcap (.one 0 4 (.one 1 1 (.one 2 2 (.one 3 1 (.one 6 4
    (.one 7 4 (.two 4 5 4 .nil)))))))))))

theorem hole366_ok :
    checkScript theRedpart theDruleFork [] c2holes goal366.1 goal366.2.1 goal366.2.2 hole366 =
      true := by
  decide +kernel

/-- Goal of hole 367 of the hub size 8 presentation. -/
def goal367 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr79 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 367 of the hub size 8 presentation. -/
def hole367 : Script :=
  (.similar 0 2 true)

theorem hole367_ok :
    checkScript theRedpart theDruleFork [] c2holes goal367.1 goal367.2.1 goal367.2.2 hole367 =
      true := by
  decide +kernel

/-- Goal of hole 368 of the hub size 8 presentation. -/
def goal368 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr66 .pr59
    (.cons6 .pr59 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 368 of the hub size 8 presentation. -/
def hole368 : Script :=
  .reducible

theorem hole368_ok :
    checkScript theRedpart theDruleFork [] c2holes goal368.1 goal368.2.1 goal368.2.2 hole368 =
      true := by
  decide +kernel

/-- Goal of hole 369 of the hub size 8 presentation. -/
def goal369 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr67 .pr59
    (.cons6 .pr55 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons6 .pr55 .pr55
    (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 369 of the hub size 8 presentation. -/
def hole369 : Script :=
  .reducible

theorem hole369_ok :
    checkScript theRedpart theDruleFork [] c2holes goal369.1 goal369.2.1 goal369.2.2 hole369 =
      true := by
  decide +kernel

/-- Goal of hole 370 of the hub size 8 presentation. -/
def goal370 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr67 .pr59
    (.cons6 .pr59 .pr55 (.cons6 .pr56 .pr55 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67
    .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons6 .pr69
    .pr55 (.cons6 .pr56 .pr55 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55
    .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 370 of the hub size 8 presentation. -/
def hole370 : Script :=
  .reducible

theorem hole370_ok :
    checkScript theRedpart theDruleFork [] c2holes goal370.1 goal370.2.1 goal370.2.2 hole370 =
      true := by
  decide +kernel

/-- Goal of hole 371 of the hub size 8 presentation. -/
def goal371 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr67 .pr59
    (.cons6 .pr59 .pr55 (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons6 .pr69 .pr55
    (.cons6 .pr56 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 371 of the hub size 8 presentation. -/
def hole371 : Script :=
  (.hubcap (.one 1 1 (.one 2 3 (.one 6 4 (.two 0 7 5 (.two 3 4 4 (.two 3 5 6 (.two 4 5 5
    .nil))))))))

theorem hole371_ok :
    checkScript theRedpart theDruleFork [] c2holes goal371.1 goal371.2.1 goal371.2.2 hole371 =
      true := by
  decide +kernel

/-- Goal of hole 372 of the hub size 8 presentation. -/
def goal372 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr67 .pr59
    (.cons6 .pr59 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons6 .pr69 .pr55
    (.cons6 .pr56 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 372 of the hub size 8 presentation. -/
def hole372 : Script :=
  (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 4 (.one 4 0 (.one 7
    4 (.two 5 6 7 .nil)))))))) (.hubcap (.one 1 1 (.one 2 2 (.two 0 7 5 (.two 3 6 7 (.two 4 5 5
    .nil)))))))

theorem hole372_ok :
    checkScript theRedpart theDruleFork [] c2holes goal372.1 goal372.2.1 goal372.2.2 hole372 =
      true := by
  decide +kernel

/-- Goal of hole 373 of the hub size 8 presentation. -/
def goal373 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr67 .pr59
    (.cons6 .pr59 .pr55 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr77 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 373 of the hub size 8 presentation. -/
def hole373 : Script :=
  (.hubcap (.one 7 4 (.two 0 6 7 (.two 1 2 3 (.two 3 4 3 (.two 3 5 5 (.two 4 5 5 .nil)))))))

theorem hole373_ok :
    checkScript theRedpart theDruleFork [] c2holes goal373.1 goal373.2.1 goal373.2.2 hole373 =
      true := by
  decide +kernel

/-- Goal of hole 374 of the hub size 8 presentation. -/
def goal374 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr77 .pr59
    (.cons6 .pr59 .pr55 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr77 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 374 of the hub size 8 presentation. -/
def hole374 : Script :=
  (.hubcap (.one 1 0 (.one 7 4 (.two 0 2 6 (.two 3 6 5 (.two 4 5 5 .nil))))))

theorem hole374_ok :
    checkScript theRedpart theDruleFork [] c2holes goal374.1 goal374.2.1 goal374.2.2 hole374 =
      true := by
  decide +kernel

/-- Goal of hole 375 of the hub size 8 presentation. -/
def goal375 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr67 .pr59
    (.cons6 .pr59 .pr55 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr77 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 375 of the hub size 8 presentation. -/
def hole375 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 0 4 (.one 1 1 (.two 2 7 5 (.two 3 6 5 (.two 4 5 5
    .nil)))))) (.split .fan1 4 5 true false .reducible (.split .hat 1 6 false false (.hubcap (.one
    0 3 (.one 1 0 (.one 2 3 (.one 3 1 (.one 6 4 (.one 7 4 (.two 4 5 5 .nil)))))))) (.split .fan1 0
    5 true false .reducible (.split .hat 3 5 false false (.hubcap (.one 0 4 (.one 3 1 (.one 6 4
    (.one 7 4 (.two 1 2 2 (.two 4 5 5 .nil))))))) (.split .fan1 3 6 true false .reducible (.split
    .hat 1 5 true false (.hubcap (.one 0 4 (.one 1 1 (.one 2 2 (.one 3 1 (.one 6 4 (.one 7 4 (.two
    4 5 4 .nil)))))))) (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 3
    1 (.one 4 2 (.one 5 4 (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 4 5 true false (.hubcap
    (.one 0 4 (.one 1 0 (.one 2 3 (.one 3 1 (.one 4 2 (.one 7 4 (.two 5 6 6 .nil)))))))) (.split
    .hat 5 5 false false (.hubcap (.one 0 4 (.one 1 0 (.one 2 3 (.one 3 0 (.one 4 2 (.one 5 3 (.one
    6 4 (.one 7 4 .nil))))))))) (.split .hat 6 5 false false (.hubcap (.one 1 0 (.one 2 3 (.one 3 1
    (.one 7 4 (.two 0 6 7 (.two 4 5 5 .nil))))))) (.hubcap (.one 0 4 (.one 1 0 (.one 2 3 (.one 3 1
    (.one 4 1 (.one 5 3 (.one 6 4 (.one 7 4 .nil))))))))))))))))))))

theorem hole375_ok :
    checkScript theRedpart theDruleFork [] c2holes goal375.1 goal375.2.1 goal375.2.2 hole375 =
      true := by
  decide +kernel

/-- Goal of hole 376 of the hub size 8 presentation. -/
def goal376 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr67 .pr56 (.cons .pr77 .pr59 (.cons .pr66 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 376 of the hub size 8 presentation. -/
def hole376 : Script :=
  (.hubcap (.one 4 0 (.one 7 4 (.two 0 1 5 (.two 2 3 5 (.two 5 6 6 .nil))))))

theorem hole376_ok :
    checkScript theRedpart theDruleFork [] c2holes goal376.1 goal376.2.1 goal376.2.2 hole376 =
      true := by
  decide +kernel

/-- Goal of hole 377 of the hub size 8 presentation. -/
def goal377 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr67 .pr56 (.cons .pr66 .pr79 (.cons .pr66 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 377 of the hub size 8 presentation. -/
def hole377 : Script :=
  (.hubcap (.one 2 2 (.one 7 4 (.two 0 1 5 (.two 3 4 3 (.two 5 6 6 .nil))))))

theorem hole377_ok :
    checkScript theRedpart theDruleFork [] c2holes goal377.1 goal377.2.1 goal377.2.2 hole377 =
      true := by
  decide +kernel

/-- Goal of hole 378 of the hub size 8 presentation. -/
def goal378 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr67 .pr59
    (.cons6 .pr59 .pr69 (.cons .pr67 .pr56 (.cons6 .pr56 .pr55 (.cons .pr66 .pr55 (.cons .pr77
    .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons6 .pr59
    .pr69 (.cons .pr67 .pr56 (.cons6 .pr56 .pr55 (.cons .pr66 .pr55 (.cons .pr77 .pr59 (.cons .pr55
    .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 378 of the hub size 8 presentation. -/
def hole378 : Script :=
  (.split .hat 3 5 true false .reducible (.split .fan1 4 5 true false .reducible (.split .spoke 0 6
    false false (.hubcap (.one 2 3 (.one 3 1 (.one 4 2 (.one 7 4 (.two 0 1 4 (.two 5 6 6
    .nil))))))) (.split .spoke 2 6 false false (.hubcap (.one 2 2 (.one 3 1 (.one 4 2 (.one 7 4
    (.two 0 1 5 (.two 5 6 6 .nil))))))) (.split .fan1 2 5 true false .reducible (.split .hat 1 5
    false false (.hubcap (.one 2 3 (.one 3 1 (.one 4 2 (.one 7 4 (.two 0 1 4 (.two 5 6 6
    .nil))))))) (.hubcap (.one 2 2 (.one 3 1 (.one 4 2 (.one 7 4 (.two 0 1 5 (.two 5 6 6
    .nil)))))))))))))

theorem hole378_ok :
    checkScript theRedpart theDruleFork [] c2holes goal378.1 goal378.2.1 goal378.2.2 hole378 =
      true := by
  decide +kernel

/-- Goal of hole 379 of the hub size 8 presentation. -/
def goal379 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr67 .pr59
    (.cons6 .pr59 .pr69 (.cons .pr67 .pr56 (.cons6 .pr56 .pr66 (.cons .pr66 .pr55 (.cons .pr77
    .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons6 .pr59
    .pr69 (.cons .pr67 .pr56 (.cons6 .pr56 .pr66 (.cons .pr66 .pr55 (.cons .pr77 .pr59 (.cons .pr55
    .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 379 of the hub size 8 presentation. -/
def hole379 : Script :=
  (.hubcap (.one 2 2 (.one 3 2 (.one 4 1 (.one 7 4 (.two 0 1 5 (.two 5 6 6 .nil)))))))

theorem hole379_ok :
    checkScript theRedpart theDruleFork [] c2holes goal379.1 goal379.2.1 goal379.2.2 hole379 =
      true := by
  decide +kernel

/-- Goal of hole 380 of the hub size 8 presentation. -/
def goal380 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr67 .pr56 (.cons6 .pr56 .pr79 (.cons .pr66 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 380 of the hub size 8 presentation. -/
def hole380 : Script :=
  (.split .fan1 4 5 false false (.split .spoke 2 6 true false (.hubcap (.one 4 1 (.one 7 4 (.two 0
    1 5 (.two 2 3 4 (.two 5 6 6 .nil)))))) (.split .spoke 0 6 false false (.hubcap (.one 0 4 (.one
    1 0 (.one 2 4 (.one 3 1 (.one 4 1 (.one 7 4 (.two 5 6 6 .nil)))))))) (.hubcap (.one 3 1 (.one 4
    1 (.two 0 1 5 (.two 2 7 7 (.two 5 6 6 .nil)))))))) (.split .hat 5 5 true false .reducible
    (.split .spoke 2 6 true false (.hubcap (.one 2 2 (.one 3 3 (.one 4 1 (.one 7 4 (.two 0 1 5
    (.two 5 6 5 .nil))))))) (.split .spoke 0 6 false false (.hubcap (.one 0 4 (.one 1 0 (.one 2 4
    (.one 3 2 (.one 4 1 (.one 7 4 (.two 5 6 5 .nil)))))))) (.hubcap (.one 3 2 (.one 4 1 (.two 0 1 5
    (.two 2 7 7 (.two 5 6 5 .nil))))))))))

theorem hole380_ok :
    checkScript theRedpart theDruleFork [] c2holes goal380.1 goal380.2.1 goal380.2.2 hole380 =
      true := by
  decide +kernel

/-- Goal of hole 381 of the hub size 8 presentation. -/
def goal381 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr67 .pr56 (.cons .pr77 .pr59 (.cons .pr66 .pr66 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 381 of the hub size 8 presentation. -/
def hole381 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 4 0 (.two 0 6 7 (.two 5 7 7 (.two 1 2 3 (.two 1 3 5
    (.two 2 3 5 .nil))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 2
    (.one 3 1 (.one 4 0 (.one 7 4 (.two 5 6 7 .nil)))))))) (.split .hat 1 6 false false (.hubcap
    (.one 0 3 (.one 2 1 (.one 4 0 (.one 7 4 (.two 1 3 5 (.two 5 6 7 .nil))))))) (.split .hat 1 5
    true false (.hubcap (.one 4 0 (.one 7 4 (.two 0 1 5 (.two 2 3 4 (.two 5 6 7 .nil)))))) (.split
    .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 4 (.one 4 0 (.one 7 4 (.two
    5 6 7 .nil)))))))) (.hubcap (.one 2 1 (.one 4 0 (.two 0 6 6 (.two 1 3 6 (.two 5 7 7
    .nil)))))))))))

theorem hole381_ok :
    checkScript theRedpart theDruleFork [] c2holes goal381.1 goal381.2.1 goal381.2.2 hole381 =
      true := by
  decide +kernel

/-- Goal of hole 382 of the hub size 8 presentation. -/
def goal382 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr67 .pr56 (.cons .pr66 .pr79 (.cons .pr66 .pr66 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 382 of the hub size 8 presentation. -/
def hole382 : Script :=
  (.hubcap (.one 2 2 (.one 3 1 (.one 4 1 (.one 7 4 (.two 0 1 5 (.two 5 6 7 .nil)))))))

theorem hole382_ok :
    checkScript theRedpart theDruleFork [] c2holes goal382.1 goal382.2.1 goal382.2.2 hole382 =
      true := by
  decide +kernel

/-- Goal of hole 383 of the hub size 8 presentation. -/
def goal383 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr79
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr66 (.cons .pr77 .pr79 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 383 of the hub size 8 presentation. -/
def hole383 : Script :=
  (.hubcap (.one 7 4 (.two 0 1 5 (.two 5 6 5 (.two 2 3 5 (.two 2 4 5 (.two 3 4 3 .nil)))))))

theorem hole383_ok :
    checkScript theRedpart theDruleFork [] c2holes goal383.1 goal383.2.1 goal383.2.2 hole383 =
      true := by
  decide +kernel

/-- Goal of hole 384 of the hub size 8 presentation. -/
def goal384 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr66 (.cons .pr77 .pr56 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 384 of the hub size 8 presentation. -/
def hole384 : Script :=
  (.split .fan1 4 5 true false (.hubcap (.one 0 4 (.one 1 2 (.one 4 0 (.one 7 4 (.two 2 3 5 (.two 5
    6 5 .nil))))))) (.split .hat 7 5 true false (.split .hat 6 5 true false .reducible (.split .hat
    0 5 true false .reducible (.split .spoke 0 6 false false (.hubcap (.one 0 2 (.one 5 2 (.one 6 4
    (.one 7 4 (.two 1 2 4 (.two 3 4 3 .nil))))))) (.split .spoke 2 6 false false (.hubcap (.one 2 3
    (.one 5 2 (.one 6 4 (.one 7 4 (.two 0 1 5 (.two 3 4 2 .nil))))))) (.hubcap (.one 1 2 (.one 5 2
    (.one 6 4 (.one 7 4 (.two 0 2 5 (.two 3 4 3 .nil))))))))))) (.split .spoke 2 6 false false
    (.hubcap (.one 3 1 (.one 6 3 (.two 0 1 4 (.two 2 7 7 (.two 4 5 5 .nil)))))) (.split .spoke 0 6
    false false (.hubcap (.one 6 3 (.one 7 3 (.two 0 1 5 (.two 2 3 4 (.two 4 5 5 .nil))))))
    (.hubcap (.one 6 3 (.one 7 4 (.two 0 1 4 (.two 2 3 4 (.two 4 5 5 .nil))))))))))

theorem hole384_ok :
    checkScript theRedpart theDruleFork [] c2holes goal384.1 goal384.2.1 goal384.2.2 hole384 =
      true := by
  decide +kernel

/-- Goal of hole 385 of the hub size 8 presentation. -/
def goal385 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons6 .pr59 .pr69 (.cons .pr67 .pr56
    (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 385 of the hub size 8 presentation. -/
def hole385 : Script :=
  (.similar 0 2 true)

theorem hole385_ok :
    checkScript theRedpart theDruleFork [] c2holes goal385.1 goal385.2.1 goal385.2.2 hole385 =
      true := by
  decide +kernel

/-- Goal of hole 386 of the hub size 8 presentation. -/
def goal386 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons6 .pr59 .pr69 (.cons .pr67 .pr56
    (.cons .pr67 .pr79 (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 386 of the hub size 8 presentation. -/
def hole386 : Script :=
  (.hubcap (.two 0 1 5 (.two 2 7 5 (.two 3 6 5 (.two 4 5 5 .nil)))))

theorem hole386_ok :
    checkScript theRedpart theDruleFork [] c2holes goal386.1 goal386.2.1 goal386.2.2 hole386 =
      true := by
  decide +kernel

/-- Goal of hole 387 of the hub size 8 presentation. -/
def goal387 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr66 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons6 .pr56 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons6 .pr59 .pr69 (.cons .pr67 .pr56
    (.cons .pr66 .pr56 (.cons6 .pr56 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 387 of the hub size 8 presentation. -/
def hole387 : Script :=
  .reducible

theorem hole387_ok :
    checkScript theRedpart theDruleFork [] c2holes goal387.1 goal387.2.1 goal387.2.2 hole387 =
      true := by
  decide +kernel

/-- Goal of hole 388 of the hub size 8 presentation. -/
def goal388 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr66 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr77 .pr56 (.cons .pr67 .pr56 (.cons6 .pr56 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr56
    (.cons .pr77 .pr56 (.cons6 .pr56 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 388 of the hub size 8 presentation. -/
def hole388 : Script :=
  (.hubcap (.one 5 4 (.one 6 4 (.two 0 1 5 (.two 2 7 5 (.two 3 4 2 .nil))))))

theorem hole388_ok :
    checkScript theRedpart theDruleFork [] c2holes goal388.1 goal388.2.1 goal388.2.2 hole388 =
      true := by
  decide +kernel

/-- Goal of hole 389 of the hub size 8 presentation. -/
def goal389 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr66 .pr59 (.cons6 .pr79 .pr69
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons6 .pr56 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons6 .pr79 .pr69 (.cons .pr66 .pr56
    (.cons .pr77 .pr56 (.cons6 .pr56 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 389 of the hub size 8 presentation. -/
def hole389 : Script :=
  (.hubcap (.one 2 1 (.one 5 4 (.one 6 4 (.one 7 4 (.two 0 1 4 (.two 3 4 3 .nil)))))))

theorem hole389_ok :
    checkScript theRedpart theDruleFork [] c2holes goal389.1 goal389.2.1 goal389.2.2 hole389 =
      true := by
  decide +kernel

/-- Goal of hole 390 of the hub size 8 presentation. -/
def goal390 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr66 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons6 .pr56 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons6 .pr56 .pr69 (.cons .pr66 .pr56
    (.cons .pr77 .pr56 (.cons6 .pr56 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 390 of the hub size 8 presentation. -/
def hole390 : Script :=
  (.split .hat 2 5 true false (.hubcap (.one 2 1 (.one 6 4 (.two 0 1 5 (.two 3 4 3 (.two 5 7 7
    .nil)))))) (.split .fan1 2 5 true false .reducible (.split .hat 1 5 false false (.hubcap (.one
    0 3 (.one 1 2 (.one 2 0 (.one 5 4 (.one 6 4 (.one 7 4 (.two 3 4 3 .nil)))))))) (.split .hat 3 5
    false false (.hubcap (.one 2 1 (.one 5 4 (.one 6 4 (.one 7 4 (.two 0 1 5 (.two 3 4 2
    .nil))))))) (.split .fan1 2 6 true false .reducible (.split .hat 5 6 false false (.hubcap (.one
    0 4 (.one 1 2 (.one 2 1 (.one 3 3 (.one 4 0 (.one 5 2 (.one 6 4 (.one 7 4 .nil))))))))) (.split
    .hat 5 5 true false (.hubcap (.one 2 1 (.one 3 2 (.one 4 1 (.one 5 4 (.one 6 4 (.one 7 4 (.two
    0 1 4 .nil)))))))) (.split .fan1 5 5 true false .reducible (.split .hat 4 5 false false
    (.hubcap (.one 0 4 (.one 1 2 (.one 2 1 (.one 3 2 (.one 4 0 (.one 5 3 (.one 6 4 (.one 7 4
    .nil))))))))) (.split .hat 6 5 false false (.hubcap (.one 2 1 (.one 3 3 (.one 4 0 (.one 7 4
    (.two 0 1 5 (.two 5 6 7 .nil))))))) (.hubcap (.one 0 3 (.one 2 1 (.one 3 3 (.one 4 0 (.one 5 4
    (.one 6 4 (.two 1 7 5 .nil))))))))))))))))))

theorem hole390_ok :
    checkScript theRedpart theDruleFork [] c2holes goal390.1 goal390.2.1 goal390.2.2 hole390 =
      true := by
  decide +kernel

/-- Goal of hole 391 of the hub size 8 presentation. -/
def goal391 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons6 .pr59 .pr69 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 (.cons6 .pr56 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 391 of the hub size 8 presentation. -/
def hole391 : Script :=
  (.split .hat 7 6 true false .reducible (.split .fan1 5 5 true false .reducible (.split .spoke 2 6
    false false (.hubcap (.one 3 1 (.one 6 4 (.two 0 1 4 (.two 2 7 7 (.two 4 5 4 .nil))))))
    (.hubcap (.one 6 4 (.one 7 4 (.two 0 1 4 (.two 2 3 4 (.two 4 5 4 .nil)))))))))

theorem hole391_ok :
    checkScript theRedpart theDruleFork [] c2holes goal391.1 goal391.2.1 goal391.2.2 hole391 =
      true := by
  decide +kernel

/-- Goal of hole 392 of the hub size 8 presentation. -/
def goal392 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr66 .pr55 (.cons6 .pr59 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons6 .pr56 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 392 of the hub size 8 presentation. -/
def hole392 : Script :=
  (.similar 0 2 true)

theorem hole392_ok :
    checkScript theRedpart theDruleFork [] c2holes goal392.1 goal392.2.1 goal392.2.2 hole392 =
      true := by
  decide +kernel

/-- Goal of hole 393 of the hub size 8 presentation. -/
def goal393 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79
    .nil)))))))), (.cons .pr66 .pr69 (.cons6 .pr59 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons6 .pr56 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr79 .nil)))))))))

/-- Hole 393 of the hub size 8 presentation. -/
def hole393 : Script :=
  (.hubcap (.one 0 2 (.one 1 3 (.one 6 3 (.one 7 3 (.two 2 3 5 (.two 4 5 4 .nil)))))))

theorem hole393_ok :
    checkScript theRedpart theDruleFork [] c2holes goal393.1 goal393.2.1 goal393.2.2 hole393 =
      true := by
  decide +kernel

/-- Goal of hole 394 of the hub size 8 presentation. -/
def goal394 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69
    .nil)))))))), (.cons .pr66 .pr69 (.cons6 .pr59 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons6 .pr56 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr66 .nil)))))))))

/-- Hole 394 of the hub size 8 presentation. -/
def hole394 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 6 3 (.one 7 3 (.two 0 1 4 (.two 2 3 5 (.two 4 5 5
    .nil)))))) (.hubcap (.one 6 3 (.one 7 3 (.two 0 1 5 (.two 2 3 5 (.two 4 5 4 .nil)))))))

theorem hole394_ok :
    checkScript theRedpart theDruleFork [] c2holes goal394.1 goal394.2.1 goal394.2.2 hole394 =
      true := by
  decide +kernel

/-- Goal of hole 395 of the hub size 8 presentation. -/
def goal395 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr66 .pr69 (.cons6 .pr79 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons6 .pr56 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 395 of the hub size 8 presentation. -/
def hole395 : Script :=
  (.hubcap (.one 6 4 (.one 7 4 (.two 0 1 3 (.two 2 3 4 (.two 4 5 5 .nil))))))

theorem hole395_ok :
    checkScript theRedpart theDruleFork [] c2holes goal395.1 goal395.2.1 goal395.2.2 hole395 =
      true := by
  decide +kernel

/-- Goal of hole 396 of the hub size 8 presentation. -/
def goal396 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr66 .pr69 (.cons6 .pr56 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons6 .pr56 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 396 of the hub size 8 presentation. -/
def hole396 : Script :=
  (.split .hat 5 6 false false (.hubcap (.one 6 4 (.one 7 4 (.two 0 1 5 (.two 2 3 4 (.two 4 5 3
    .nil)))))) (.split .hat 1 5 false true (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1
    1 (.one 6 4 (.one 7 4 (.two 2 3 3 (.two 4 5 5 .nil))))))) (.split .hat 3 5 false false (.hubcap
    (.one 6 4 (.one 7 4 (.two 0 1 4 (.two 2 3 3 (.two 4 5 5 .nil)))))) (.split .spoke 2 6 true
    false (.hubcap (.one 6 4 (.one 7 4 (.two 0 1 3 (.two 2 3 4 (.two 4 5 5 .nil)))))) (.split .fan1
    2 5 true false .reducible (.split .spoke 3 6 false false (.hubcap (.one 0 4 (.one 1 1 (.one 2 1
    (.one 3 1 (.one 6 4 (.one 7 4 (.two 4 5 5 .nil)))))))) (.split .fan1 3 6 true false .reducible
    (.split .hat 4 5 true false (.hubcap (.one 0 4 (.one 1 1 (.one 2 3 (.one 3 1 (.one 6 4 (.one 7
    4 (.two 4 5 3 .nil)))))))) (.split .hat 5 5 false false (.hubcap (.one 0 4 (.one 1 1 (.one 2 3
    (.one 3 0 (.one 4 1 (.one 5 3 (.one 6 4 (.one 7 4 .nil))))))))) (.hubcap (.one 0 2 (.one 1 1
    (.one 2 3 (.one 3 1 (.one 6 4 (.one 7 4 (.two 4 5 5 .nil)))))))))))))))) (.split .hat 5 5 false
    false (.similar 0 2 true) (.split .hat 6 6 true false .reducible (.split .hat 0 6 true false
    .reducible (.hubcap (.one 0 2 (.one 1 2 (.one 4 2 (.one 5 2 (.one 6 4 (.one 7 4 (.two 2 3 4
    .nil)))))))))))))

theorem hole396_ok :
    checkScript theRedpart theDruleFork [] c2holes goal396.1 goal396.2.1 goal396.2.2 hole396 =
      true := by
  decide +kernel

/-- Goal of hole 397 of the hub size 8 presentation. -/
def goal397 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 397 of the hub size 8 presentation. -/
def hole397 : Script :=
  (.similar 0 1 false)

theorem hole397_ok :
    checkScript theRedpart theDruleFork [] c2holes goal397.1 goal397.2.1 goal397.2.2 hole397 =
      true := by
  decide +kernel

/-- Goal of hole 398 of the hub size 8 presentation. -/
def goal398 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 398 of the hub size 8 presentation. -/
def hole398 : Script :=
  (.similar 0 5 false)

theorem hole398_ok :
    checkScript theRedpart theDruleFork [] c2holes goal398.1 goal398.2.1 goal398.2.2 hole398 =
      true := by
  decide +kernel

/-- Goal of hole 399 of the hub size 8 presentation. -/
def goal399 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 399 of the hub size 8 presentation. -/
def hole399 : Script :=
  (.similar 0 6 false)

theorem hole399_ok :
    checkScript theRedpart theDruleFork [] c2holes goal399.1 goal399.2.1 goal399.2.2 hole399 =
      true := by
  decide +kernel

/-- Goal of hole 400 of the hub size 8 presentation. -/
def goal400 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 400 of the hub size 8 presentation. -/
def hole400 : Script :=
  (.similar 0 3 false)

theorem hole400_ok :
    checkScript theRedpart theDruleFork [] c2holes goal400.1 goal400.2.1 goal400.2.2 hole400 =
      true := by
  decide +kernel

/-- Goal of hole 401 of the hub size 8 presentation. -/
def goal401 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 401 of the hub size 8 presentation. -/
def hole401 : Script :=
  .reducible

theorem hole401_ok :
    checkScript theRedpart theDruleFork [] c2holes goal401.1 goal401.2.1 goal401.2.2 hole401 =
      true := by
  decide +kernel

/-- Goal of hole 402 of the hub size 8 presentation. -/
def goal402 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 402 of the hub size 8 presentation. -/
def hole402 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 4 2 (.one 5 0 (.one 6 2 (.one 7 3 (.two 2 3 5 .nil))))))))

theorem hole402_ok :
    checkScript theRedpart theDruleFork [] c2holes goal402.1 goal402.2.1 goal402.2.2 hole402 =
      true := by
  decide +kernel

/-- Goal of hole 403 of the hub size 8 presentation. -/
def goal403 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr56 .pr59
    (.cons .pr56 .pr59 (.cons .pr55 .pr79 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr79 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 403 of the hub size 8 presentation. -/
def hole403 : Script :=
  (.hubcap (.one 2 2 (.one 3 1 (.one 4 3 (.two 0 1 6 (.two 5 6 6 (.two 5 7 6 (.two 6 7 5
    .nil))))))))

theorem hole403_ok :
    checkScript theRedpart theDruleFork [] c2holes goal403.1 goal403.2.1 goal403.2.2 hole403 =
      true := by
  decide +kernel

/-- Goal of hole 404 of the hub size 8 presentation. -/
def goal404 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr66 .pr59
    (.cons6 .pr59 .pr55 (.cons .pr55 .pr56 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr55 .pr56 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 404 of the hub size 8 presentation. -/
def hole404 : Script :=
  .reducible

theorem hole404_ok :
    checkScript theRedpart theDruleFork [] c2holes goal404.1 goal404.2.1 goal404.2.2 hole404 =
      true := by
  decide +kernel

/-- The goals of the holes of part 10. -/
def part10Holes : List ScriptGoal :=
  [goal361, goal362, goal363, goal364, goal365, goal366, goal367, goal368, goal369, goal370,
    goal371, goal372, goal373, goal374, goal375, goal376, goal377, goal378, goal379, goal380,
    goal381, goal382, goal383, goal384, goal385, goal386, goal387, goal388, goal389, goal390,
    goal391, goal392, goal393, goal394, goal395, goal396, goal397, goal398, goal399, goal400,
    goal401, goal402, goal403, goal404]

theorem part10Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part10Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole361_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole362_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole363_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole364_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole365_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole366_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole367_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole368_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole369_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole370_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole371_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole372_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole373_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole374_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole375_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole376_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole377_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole378_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole379_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole380_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole381_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole382_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole383_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole384_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole385_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole386_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole387_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole388_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole389_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole390_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole391_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole392_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole393_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole394_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole395_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole396_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole397_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole398_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole399_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole400_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole401_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole402_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole403_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole404_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
