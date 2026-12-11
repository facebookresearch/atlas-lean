/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present9.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present9Cuts

/-!
# Presentation for hub size 9, part 11

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): subtrees of the presentation script for hub size 9, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Goal of hole 411 of the hub size 9 presentation. -/
def goal411 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 411 of the hub size 9 presentation. -/
def hole411 : Script :=
  (.hubcap (.one 0 4 (.one 3 3 (.one 4 5 (.two 1 2 5 (.two 5 8 7 (.two 6 7 6 .nil)))))))

theorem hole411_ok :
    checkScript theRedpart theDruleFork [] c2holes goal411.1 goal411.2.1 goal411.2.2 hole411 =
      true := by
  decide +kernel

/-- Goal of hole 412 of the hub size 9 presentation. -/
def goal412 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr69 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr79 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 412 of the hub size 9 presentation. -/
def hole412 : Script :=
  (.hubcap (.one 0 3 (.one 3 4 (.one 4 5 (.two 1 2 5 (.two 5 8 7 (.two 6 7 6 .nil)))))))

theorem hole412_ok :
    checkScript theRedpart theDruleFork [] c2holes goal412.1 goal412.2.1 goal412.2.2 hole412 =
      true := by
  decide +kernel

/-- Goal of hole 413 of the hub size 9 presentation. -/
def goal413 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr79 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 413 of the hub size 9 presentation. -/
def hole413 : Script :=
  (.hubcap (.one 2 3 (.one 3 4 (.one 4 5 (.two 0 1 5 (.two 5 8 7 (.two 6 7 6 .nil)))))))

theorem hole413_ok :
    checkScript theRedpart theDruleFork [] c2holes goal413.1 goal413.2.1 goal413.2.2 hole413 =
      true := by
  decide +kernel

/-- Goal of hole 414 of the hub size 9 presentation. -/
def goal414 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons .pr55 .pr59 (.cons .pr66 .pr69
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 414 of the hub size 9 presentation. -/
def hole414 : Script :=
  (.hubcap (.one 0 4 (.one 3 3 (.one 4 4 (.two 1 2 6 (.two 5 8 7 (.two 6 7 6 .nil)))))))

theorem hole414_ok :
    checkScript theRedpart theDruleFork [] c2holes goal414.1 goal414.2.1 goal414.2.2 hole414 =
      true := by
  decide +kernel

/-- Goal of hole 415 of the hub size 9 presentation. -/
def goal415 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons .pr55 .pr59 (.cons6 .pr55 .pr55
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons .pr55 .pr59 (.cons6 .pr55 .pr55
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 415 of the hub size 9 presentation. -/
def hole415 : Script :=
  .reducible

theorem hole415_ok :
    checkScript theRedpart theDruleFork [] c2holes goal415.1 goal415.2.1 goal415.2.2 hole415 =
      true := by
  decide +kernel

/-- Goal of hole 416 of the hub size 9 presentation. -/
def goal416 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons .pr55 .pr59 (.cons6 .pr55 .pr69
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 416 of the hub size 9 presentation. -/
def hole416 : Script :=
  (.hubcap (.one 2 4 (.one 4 5 (.one 8 3 (.two 0 1 6 (.two 3 5 7 (.two 6 7 5 .nil)))))))

theorem hole416_ok :
    checkScript theRedpart theDruleFork [] c2holes goal416.1 goal416.2.1 goal416.2.2 hole416 =
      true := by
  decide +kernel

/-- Goal of hole 417 of the hub size 9 presentation. -/
def goal417 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons .pr55 .pr79 (.cons6 .pr55 .pr69
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 417 of the hub size 9 presentation. -/
def hole417 : Script :=
  (.hubcap (.one 3 3 (.one 4 5 (.two 5 8 7 (.two 6 7 6 (.two 0 1 7 (.two 0 2 6 (.two 1 2 6
    .nil))))))))

theorem hole417_ok :
    checkScript theRedpart theDruleFork [] c2holes goal417.1 goal417.2.1 goal417.2.2 hole417 =
      true := by
  decide +kernel

/-- Goal of hole 418 of the hub size 9 presentation. -/
def goal418 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons6 .pr56 .pr55 (.cons .pr55 .pr56 (.cons6 .pr55
    .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55
    .nil))))))))), (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons6 .pr56 .pr55 (.cons .pr55 .pr56
    (.cons6 .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55
    .nil))))))))))

/-- Hole 418 of the hub size 9 presentation. -/
def hole418 : Script :=
  .reducible

theorem hole418_ok :
    checkScript theRedpart theDruleFork [] c2holes goal418.1 goal418.2.1 goal418.2.2 hole418 =
      true := by
  decide +kernel

/-- Goal of hole 419 of the hub size 9 presentation. -/
def goal419 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons6 .pr56 .pr69 (.cons .pr55 .pr66 (.cons6 .pr55
    .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55
    .nil))))))))))

/-- Hole 419 of the hub size 9 presentation. -/
def hole419 : Script :=
  (.hubcap (.one 2 3 (.one 3 3 (.one 4 5 (.two 0 1 6 (.two 5 8 7 (.two 6 7 6 .nil)))))))

theorem hole419_ok :
    checkScript theRedpart theDruleFork [] c2holes goal419.1 goal419.2.1 goal419.2.2 hole419 =
      true := by
  decide +kernel

/-- Goal of hole 420 of the hub size 9 presentation. -/
def goal420 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons6 .pr56 .pr69 (.cons .pr55 .pr55 (.cons6 .pr55
    .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55
    .nil))))))))))

/-- Hole 420 of the hub size 9 presentation. -/
def hole420 : Script :=
  (.split .spoke 7 6 false false (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 1 3 (.one
    2 3 (.one 3 4 (.one 4 5 (.one 5 3 (.one 8 3 (.two 6 7 5 .nil))))))))) (.split .fan1 1 5 true
    false .reducible (.split .spoke 6 6 false false (.hubcap (.one 0 4 (.one 3 4 (.one 4 5 (.one 5
    3 (.one 8 3 (.two 1 2 7 (.two 6 7 4 .nil)))))))) (.split .hat 1 5 false false (.hubcap (.one 0
    3 (.one 3 4 (.one 4 5 (.one 5 3 (.one 8 3 (.two 1 2 7 (.two 6 7 5 .nil)))))))) (.split .fan1 1
    6 true false .reducible (.split .hat 2 5 false false (.hubcap (.one 0 4 (.one 2 3 (.one 3 4
    (.one 4 5 (.one 5 3 (.two 1 8 6 (.two 6 7 5 .nil)))))))) (.hubcap (.one 0 4 (.one 2 4 (.one 3 4
    (.one 4 5 (.one 5 3 (.two 1 8 5 (.two 6 7 5 .nil)))))))))))))) (.split .fan1 7 5 true false
    .reducible (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 3 (.one 3 4
    (.one 8 4 (.two 4 6 7 (.two 5 7 6 .nil)))))))) (.split .fan1 1 5 true false .reducible (.split
    .hat 0 5 false false (.hubcap (.one 0 3 (.one 3 4 (.one 8 3 (.two 1 2 7 (.two 4 6 7 (.two 5 7 6
    .nil))))))) (.split .fan1 0 5 true false .reducible (.split .hat 1 5 false false (.split .spoke
    6 6 true false (.hubcap (.one 0 3 (.one 3 4 (.one 4 4 (.one 5 2 (.one 8 4 (.two 1 2 7 (.two 6 7
    6 .nil)))))))) (.split .hat 5 5 false false (.hubcap (.one 0 3 (.one 3 4 (.one 4 4 (.one 5 2
    (.one 6 3 (.one 7 3 (.one 8 4 (.two 1 2 7 .nil))))))))) (.hubcap (.one 0 3 (.one 3 4 (.one 4 5
    (.one 5 3 (.one 6 1 (.one 7 3 (.one 8 4 (.two 1 2 7 .nil))))))))))) (.split .fan1 0 6 true
    false .reducible (.split .fan1 1 6 true false .reducible (.split .spoke 6 6 true false (.hubcap
    (.one 0 4 (.one 3 4 (.one 4 4 (.one 5 2 (.one 8 4 (.two 1 2 6 (.two 6 7 6 .nil)))))))) (.split
    .hat 5 5 false false (.hubcap (.one 0 4 (.one 3 4 (.one 4 4 (.one 5 2 (.one 6 3 (.one 7 3 (.one
    8 4 (.two 1 2 6 .nil))))))))) (.hubcap (.one 0 4 (.one 3 4 (.one 4 5 (.one 5 3 (.one 6 1 (.one
    7 3 (.one 8 4 (.two 1 2 6 .nil))))))))))))))))))))

theorem hole420_ok :
    checkScript theRedpart theDruleFork [] c2holes goal420.1 goal420.2.1 goal420.2.2 hole420 =
      true := by
  decide +kernel

/-- Goal of hole 421 of the hub size 9 presentation. -/
def goal421 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 421 of the hub size 9 presentation. -/
def hole421 : Script :=
  (.hubcap (.one 5 3 (.one 6 0 (.one 7 3 (.two 0 3 8 (.two 1 4 8 (.two 2 8 8 .nil)))))))

theorem hole421_ok :
    checkScript theRedpart theDruleFork [] c2holes goal421.1 goal421.2.1 goal421.2.2 hole421 =
      true := by
  decide +kernel

/-- Goal of hole 422 of the hub size 9 presentation. -/
def goal422 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 422 of the hub size 9 presentation. -/
def hole422 : Script :=
  (.hubcap (.one 0 5 (.one 7 0 (.one 8 3 (.two 1 4 8 (.two 2 5 8 (.two 3 6 6 .nil)))))))

theorem hole422_ok :
    checkScript theRedpart theDruleFork [] c2holes goal422.1 goal422.2.1 goal422.2.2 hole422 =
      true := by
  decide +kernel

/-- Goal of hole 423 of the hub size 9 presentation. -/
def goal423 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 423 of the hub size 9 presentation. -/
def hole423 : Script :=
  (.hubcap (.one 0 2 (.one 1 3 (.one 2 5 (.one 3 3 (.one 4 5 (.two 5 8 6 (.two 6 7 6 .nil))))))))

theorem hole423_ok :
    checkScript theRedpart theDruleFork [] c2holes goal423.1 goal423.2.1 goal423.2.2 hole423 =
      true := by
  decide +kernel

/-- Goal of hole 424 of the hub size 9 presentation. -/
def goal424 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 424 of the hub size 9 presentation. -/
def hole424 : Script :=
  (.hubcap (.one 0 4 (.one 1 3 (.one 2 2 (.one 3 3 (.one 4 5 (.two 5 8 7 (.two 6 7 6 .nil))))))))

theorem hole424_ok :
    checkScript theRedpart theDruleFork [] c2holes goal424.1 goal424.2.1 goal424.2.2 hole424 =
      true := by
  decide +kernel

/-- Goal of hole 425 of the hub size 9 presentation. -/
def goal425 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 425 of the hub size 9 presentation. -/
def hole425 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 3 (.one 4 2 (.two 5 8 6 (.two 6 7 6 .nil))))))))

theorem hole425_ok :
    checkScript theRedpart theDruleFork [] c2holes goal425.1 goal425.2.1 goal425.2.2 hole425 =
      true := by
  decide +kernel

/-- Goal of hole 426 of the hub size 9 presentation. -/
def goal426 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr68 .pr69 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 426 of the hub size 9 presentation. -/
def hole426 : Script :=
  (.hubcap (.one 3 3 (.two 0 1 6 (.two 2 4 8 (.two 5 8 7 (.two 6 7 6 .nil))))))

theorem hole426_ok :
    checkScript theRedpart theDruleFork [] c2holes goal426.1 goal426.2.1 goal426.2.2 hole426 =
      true := by
  decide +kernel

/-- Goal of hole 427 of the hub size 9 presentation. -/
def goal427 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr69
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr67 .pr69
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 427 of the hub size 9 presentation. -/
def hole427 : Script :=
  (.hubcap (.one 0 4 (.two 1 8 6 (.two 2 4 8 (.two 3 5 6 (.two 6 7 6 .nil))))))

theorem hole427_ok :
    checkScript theRedpart theDruleFork [] c2holes goal427.1 goal427.2.1 goal427.2.2 hole427 =
      true := by
  decide +kernel

/-- Goal of hole 428 of the hub size 9 presentation. -/
def goal428 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr67 .pr55
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 428 of the hub size 9 presentation. -/
def hole428 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 4 (.one 3 2 (.one 4 4 (.one 5
    3 (.one 8 4 (.two 6 7 6 .nil))))))))) (.split .fan1 4 5 true false .reducible (.split .spoke 6
    6 true false (.hubcap (.one 0 4 (.one 3 3 (.one 4 5 (.two 1 8 5 (.two 2 5 7 (.two 6 7 6
    .nil))))))) (.split .spoke 7 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 4 (.one 3 3
    (.one 4 5 (.one 5 3 (.one 8 3 (.two 6 7 4 .nil))))))))) (.split .hat 1 6 true false (.hubcap
    (.one 0 4 (.one 1 3 (.one 2 4 (.one 3 3 (.one 4 5 (.one 5 3 (.one 8 3 (.two 6 7 5 .nil)))))))))
    (.split .hat 3 5 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 3 (.one 3 3 (.one 4 5 (.one 5
    3 (.one 8 4 (.two 6 7 6 .nil))))))))) (.split .fan1 2 5 true false .reducible (.split .hat 5 5
    false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 4 (.one 3 3 (.one 4 4 (.one 5 2 (.one 6 4
    (.one 7 3 (.one 8 4 .nil)))))))))) (.hubcap (.one 0 4 (.one 1 2 (.one 2 4 (.one 3 3 (.one 4 5
    (.one 5 3 (.one 6 1 (.one 7 3 (.one 8 4 .nil))))))))))))))))))

theorem hole428_ok :
    checkScript theRedpart theDruleFork [] c2holes goal428.1 goal428.2.1 goal428.2.2 hole428 =
      true := by
  decide +kernel

/-- Goal of hole 429 of the hub size 9 presentation. -/
def goal429 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr66 (.cons .pr55 .pr59 (.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr67 .pr55
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 429 of the hub size 9 presentation. -/
def hole429 : Script :=
  (.split .spoke 4 6 true false .reducible (.split .fan1 2 5 true false .reducible (.split .spoke 6
    6 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 3 (.one 4 4 (.one 5 2 (.one 8 3
    (.two 6 7 5 .nil))))))))) (.split .spoke 7 6 true false (.hubcap (.one 0 4 (.one 1 4 (.one 2 5
    (.one 3 3 (.one 4 3 (.one 5 3 (.one 8 2 (.two 6 7 6 .nil))))))))) (.split .hat 1 6 true false
    (.hubcap (.one 0 4 (.one 3 3 (.one 4 4 (.one 5 3 (.one 8 2 (.two 1 2 8 (.two 6 7 6 .nil))))))))
    (.split .hat 3 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 4 (.one 3 2 (.one 4 4 (.one 5
    3 (.one 6 3 (.one 7 4 (.one 8 3 .nil)))))))))) (.split .fan1 2 6 true false .reducible (.split
    .hat 5 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 5 (.one 3 3 (.one 4 3 (.one 5 3 (.one
    6 2 (.one 7 4 (.one 8 3 .nil)))))))))) (.split .fan2 4 5 true false .reducible (.split .hat 6 5
    false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 5 (.one 3 3 (.one 4 4 (.one 5 2 (.one 6 2
    (.one 7 4 (.one 8 3 .nil)))))))))) (.hubcap (.one 0 4 (.one 1 3 (.one 2 5 (.one 3 3 (.one 4 4
    (.one 5 3 (.one 6 3 (.two 7 8 5 .nil)))))))))))))))))))

theorem hole429_ok :
    checkScript theRedpart theDruleFork [] c2holes goal429.1 goal429.2.1 goal429.2.2 hole429 =
      true := by
  decide +kernel

/-- Goal of hole 430 of the hub size 9 presentation. -/
def goal430 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 430 of the hub size 9 presentation. -/
def hole430 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 2 (.one 3 2 (.one 4 4 (.one 5
    3 (.one 6 4 (.two 7 8 7 .nil))))))))) (.split .hat 1 5 false false (.hubcap (.one 0 4 (.one 1 2
    (.one 2 2 (.one 3 3 (.one 4 5 (.one 5 4 (.one 8 4 (.two 6 7 6 .nil))))))))) (.hubcap (.one 0 5
    (.one 1 3 (.one 4 5 (.two 2 3 4 (.two 5 8 7 (.two 6 7 6 .nil)))))))))

theorem hole430_ok :
    checkScript theRedpart theDruleFork [] c2holes goal430.1 goal430.2.1 goal430.2.2 hole430 =
      true := by
  decide +kernel

/-- Goal of hole 431 of the hub size 9 presentation. -/
def goal431 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 431 of the hub size 9 presentation. -/
def hole431 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 4 (.one 3 2 (.one 4 2 (.one 5
    3 (.one 6 4 (.two 7 8 7 .nil))))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 5 (.one 1
    4 (.one 2 5 (.one 3 3 (.one 4 2 (.one 5 2 (.one 8 3 (.two 6 7 5 .nil))))))))) (.split .spoke 7
    6 true false (.hubcap (.one 0 4 (.one 1 4 (.one 2 5 (.one 3 3 (.one 4 2 (.one 5 3 (.one 6 4
    (.one 7 3 (.one 8 2 .nil)))))))))) (.split .hat 1 5 false false (.hubcap (.one 0 4 (.one 1 3
    (.one 2 5 (.one 3 3 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 4 (.one 8 3 .nil)))))))))) (.hubcap
    (.one 0 5 (.one 1 4 (.one 3 3 (.one 5 3 (.one 6 3 (.two 2 4 6 (.two 7 8 6 .nil))))))))))))

theorem hole431_ok :
    checkScript theRedpart theDruleFork [] c2holes goal431.1 goal431.2.1 goal431.2.2 hole431 =
      true := by
  decide +kernel

/-- Goal of hole 432 of the hub size 9 presentation. -/
def goal432 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr69 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr55 .pr69 (.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 432 of the hub size 9 presentation. -/
def hole432 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 3 3 (.two 2 4 8 (.two 5 8 7 (.two 6 7 6 .nil)))))))

theorem hole432_ok :
    checkScript theRedpart theDruleFork [] c2holes goal432.1 goal432.2.1 goal432.2.2 hole432 =
      true := by
  decide +kernel

/-- Goal of hole 433 of the hub size 9 presentation. -/
def goal433 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr55 .pr69 (.cons .pr67 .pr55 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 433 of the hub size 9 presentation. -/
def hole433 : Script :=
  (.hubcap (.one 0 4 (.two 1 3 5 (.two 2 4 8 (.two 5 8 7 (.two 6 7 6 .nil))))))

theorem hole433_ok :
    checkScript theRedpart theDruleFork [] c2holes goal433.1 goal433.2.1 goal433.2.2 hole433 =
      true := by
  decide +kernel

/-- Goal of hole 434 of the hub size 9 presentation. -/
def goal434 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr55 .pr69 (.cons .pr67 .pr55 (.cons .pr55 .pr55 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 434 of the hub size 9 presentation. -/
def hole434 : Script :=
  (.split .hat 4 5 false false (.hubcap (.one 0 4 (.one 2 4 (.one 4 4 (.two 1 5 6 (.two 3 8 6 (.two
    6 7 6 .nil))))))) (.split .hat 5 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one 3 3 (.two 2 4
    8 (.two 5 8 6 (.two 6 7 6 .nil))))))) (.split .spoke 4 6 true false (.hubcap (.one 0 4 (.one 1
    2 (.one 2 4 (.one 3 3 (.one 4 5 (.one 5 3 (.one 6 2 (.two 7 8 7 .nil))))))))) (.split .fan2 4 5
    true false .reducible (.split .spoke 6 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 5
    (.one 4 4 (.one 5 2 (.two 3 8 6 (.two 6 7 6 .nil)))))))) (.split .spoke 7 6 true false
    .reducible (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 4 (.one 3 2
    (.one 4 4 (.one 5 3 (.one 6 3 (.one 7 4 (.one 8 3 .nil)))))))))) (.split .fan1 2 6 true false
    .reducible (.split .hat 6 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 5 (.one 3 3 (.one
    4 4 (.one 5 2 (.one 6 2 (.one 7 4 (.one 8 3 .nil)))))))))) (.hubcap (.one 0 4 (.one 1 3 (.one 2
    5 (.one 3 3 (.one 4 4 (.one 5 3 (.one 6 3 (.two 7 8 5 .nil))))))))))))))))))

theorem hole434_ok :
    checkScript theRedpart theDruleFork [] c2holes goal434.1 goal434.2.1 goal434.2.2 hole434 =
      true := by
  decide +kernel

/-- Goal of hole 435 of the hub size 9 presentation. -/
def goal435 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr69
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 435 of the hub size 9 presentation. -/
def hole435 : Script :=
  (.split .spoke 4 6 true false (.similar 0 4 true) (.split .spoke 2 6 false false (.hubcap (.one 0
    5 (.one 1 3 (.one 2 4 (.one 3 2 (.one 4 3 (.one 5 3 (.one 8 4 (.two 6 7 6 .nil))))))))) (.split
    .spoke 6 6 false false (.hubcap (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 3 (.one 4 3 (.one 5 2
    (.one 8 3 (.two 6 7 5 .nil))))))))) (.split .spoke 7 6 true false (.hubcap (.one 0 4 (.one 1 4
    (.one 2 5 (.one 3 3 (.one 4 2 (.one 5 3 (.one 6 4 (.one 7 3 (.one 8 2 .nil)))))))))) (.split
    .hat 2 5 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 4 (.one 3 3 (.one 4 3 (.one 5 3 (.one
    6 3 (.two 7 8 6 .nil))))))))) (.split .fan1 2 5 true false .reducible (.split .hat 3 5 false
    false (.hubcap (.one 0 5 (.one 1 4 (.one 2 4 (.one 3 2 (.one 4 3 (.one 5 3 (.one 6 3 (.two 7 8
    6 .nil))))))))) (.split .fan1 2 6 true false .reducible (.split .hat 5 5 false false (.hubcap
    (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 3 (.one 4 2 (.one 5 3 (.one 6 2 (.two 7 8 6 .nil)))))))))
    (.split .hat 6 5 false false (.hubcap (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 3 (.one 4 3 (.one 5
    2 (.one 6 2 (.two 7 8 6 .nil))))))))) (.split .fan1 6 5 true false .reducible (.split .hat 4 6
    true false (.hubcap (.one 0 5 (.one 1 4 (.one 2 5 (.one 3 3 (.one 4 2 (.one 5 3 (.one 6 3 (.two
    7 8 5 .nil))))))))) (.split .hat 7 5 false false (.hubcap (.one 0 5 (.one 1 4 (.one 2 5 (.one 3
    3 (.one 4 3 (.one 5 3 (.one 6 3 (.two 7 8 4 .nil))))))))) (.hubcap (.one 0 4 (.one 1 4 (.one 2
    5 (.one 3 3 (.one 4 3 (.one 5 3 (.one 6 3 (.one 7 3 (.one 8 2 .nil)))))))))))))))))))))))

theorem hole435_ok :
    checkScript theRedpart theDruleFork [] c2holes goal435.1 goal435.2.1 goal435.2.2 hole435 =
      true := by
  decide +kernel

/-- Goal of hole 436 of the hub size 9 presentation. -/
def goal436 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr55
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 436 of the hub size 9 presentation. -/
def hole436 : Script :=
  (.split .spoke 4 6 true false .reducible (.split .spoke 6 6 false false (.hubcap (.one 0 5 (.one
    1 4 (.one 2 4 (.one 3 3 (.one 4 4 (.one 5 2 (.one 8 3 (.two 6 7 5 .nil))))))))) (.split .spoke
    7 6 true false (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 3 (.one 4 3 (.one 5 3 (.one 6 4
    (.one 7 3 (.one 8 2 .nil)))))))))) (.split .hat 5 5 false false (.hubcap (.one 0 5 (.one 1 4
    (.one 2 4 (.one 3 3 (.one 4 3 (.one 5 3 (.one 6 2 (.two 7 8 6 .nil))))))))) (.split .hat 6 5
    false false (.hubcap (.one 0 5 (.one 1 4 (.one 2 4 (.one 3 3 (.one 4 4 (.one 5 2 (.one 6 2
    (.two 7 8 6 .nil))))))))) (.hubcap (.one 0 5 (.one 2 4 (.one 4 4 (.one 5 3 (.one 6 3 (.two 1 3
    6 (.two 7 8 5 .nil)))))))))))))

theorem hole436_ok :
    checkScript theRedpart theDruleFork [] c2holes goal436.1 goal436.2.1 goal436.2.2 hole436 =
      true := by
  decide +kernel

/-- Goal of hole 437 of the hub size 9 presentation. -/
def goal437 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 437 of the hub size 9 presentation. -/
def hole437 : Script :=
  (.hubcap (.one 0 5 (.one 1 3 (.one 2 4 (.one 3 2 (.one 4 4 (.two 5 8 6 (.two 6 7 6 .nil))))))))

theorem hole437_ok :
    checkScript theRedpart theDruleFork [] c2holes goal437.1 goal437.2.1 goal437.2.2 hole437 =
      true := by
  decide +kernel

/-- Goal of hole 438 of the hub size 9 presentation. -/
def goal438 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr79 (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons6 .pr55
    .pr55 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr59 .pr79 (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 438 of the hub size 9 presentation. -/
def hole438 : Script :=
  .reducible

theorem hole438_ok :
    checkScript theRedpart theDruleFork [] c2holes goal438.1 goal438.2.1 goal438.2.2 hole438 =
      true := by
  decide +kernel

/-- Goal of hole 439 of the hub size 9 presentation. -/
def goal439 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr79 (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons6 .pr55
    .pr66 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr59 .pr79 (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr55 .pr66 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 439 of the hub size 9 presentation. -/
def hole439 : Script :=
  (.split .hat 5 6 true false .reducible (.split .spoke 6 6 false false (.hubcap (.one 0 5 (.one 1
    3 (.one 3 3 (.one 4 4 (.one 5 2 (.two 2 8 7 (.two 6 7 6 .nil)))))))) (.hubcap (.one 0 5 (.one 1
    3 (.one 2 4 (.one 3 3 (.one 4 4 (.one 5 3 (.one 8 3 (.two 6 7 5 .nil)))))))))))

theorem hole439_ok :
    checkScript theRedpart theDruleFork [] c2holes goal439.1 goal439.2.1 goal439.2.2 hole439 =
      true := by
  decide +kernel

/-- Goal of hole 440 of the hub size 9 presentation. -/
def goal440 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons6 .pr55
    .pr79 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 440 of the hub size 9 presentation. -/
def hole440 : Script :=
  (.split .hat 5 5 false true (.split .spoke 6 6 false false (.hubcap (.one 0 5 (.one 1 3 (.one 3 3
    (.one 4 4 (.one 5 2 (.two 2 8 7 (.two 6 7 6 .nil)))))))) (.hubcap (.one 0 5 (.one 1 3 (.one 2 4
    (.one 3 3 (.one 4 4 (.one 5 3 (.one 8 3 (.two 6 7 5 .nil)))))))))) (.split .hat 0 5 false false
    (.similar 0 4 true) (.split .hat 2 5 true false (.hubcap (.one 0 5 (.one 1 3 (.one 3 3 (.one 4
    5 (.one 8 3 (.two 2 5 7 (.two 6 7 4 .nil)))))))) (.split .spoke 6 6 true false (.hubcap (.one 0
    5 (.one 1 3 (.one 3 3 (.one 4 5 (.one 8 3 (.two 2 5 6 (.two 6 7 5 .nil)))))))) (.split .spoke 7
    6 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 3 (.one 3 3 (.one 4 5 (.one 5 3 (.one 8 3
    (.two 6 7 4 .nil))))))))) (.split .hat 7 5 true false .reducible (.split .hat 2 6 true false
    (.hubcap (.one 0 5 (.one 1 3 (.one 2 2 (.one 3 3 (.one 4 5 (.one 5 3 (.one 8 4 (.two 6 7 5
    .nil))))))))) (.split .hat 3 5 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 2 (.one 3 3
    (.one 4 5 (.one 5 3 (.one 8 4 (.two 6 7 5 .nil))))))))) (.hubcap (.one 0 5 (.one 1 3 (.one 2 3
    (.one 3 3 (.one 4 5 (.one 5 3 (.one 6 1 (.one 7 3 (.one 8 4 .nil))))))))))))))))))

theorem hole440_ok :
    checkScript theRedpart theDruleFork [] c2holes goal440.1 goal440.2.1 goal440.2.2 hole440 =
      true := by
  decide +kernel

/-- The goals of the holes of part 11. -/
def part11Holes : List ScriptGoal :=
  [goal411, goal412, goal413, goal414, goal415, goal416, goal417, goal418, goal419, goal420,
    goal421, goal422, goal423, goal424, goal425, goal426, goal427, goal428, goal429, goal430,
    goal431, goal432, goal433, goal434, goal435, goal436, goal437, goal438, goal439, goal440]

theorem part11Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part11Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole411_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole412_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole413_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole414_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole415_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole416_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole417_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole418_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole419_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole420_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole421_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole422_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole423_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole424_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole425_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole426_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole427_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole428_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole429_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole430_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole431_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole432_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole433_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole434_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole435_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole436_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole437_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole438_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole439_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole440_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present9
