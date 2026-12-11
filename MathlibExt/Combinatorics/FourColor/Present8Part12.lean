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
# Presentation for hub size 8, part 12

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the presentation script for hub size 8, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Goal of hole 433 of the hub size 8 presentation. -/
def goal433 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 433 of the hub size 8 presentation. -/
def hole433 : Script :=
  (.split .spoke 0 7 false false (.hubcap (.one 0 0 (.one 1 0 (.one 2 3 (.one 3 5 (.one 4 4 (.one 7
    2 (.two 5 6 5 .nil)))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2
    2 (.one 3 4 (.one 4 3 (.one 5 3 (.one 6 4 (.one 7 2 .nil))))))))) (.split .spoke 5 6 false
    false (.hubcap (.one 0 2 (.one 1 0 (.one 2 3 (.one 3 5 (.one 4 3 (.one 7 2 (.two 5 6 4
    .nil)))))))) (.split .spoke 6 7 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 3 (.one 3 5
    (.one 4 4 (.one 5 3 (.one 6 0 (.one 7 2 .nil))))))))) (.split .hat 2 5 true false (.hubcap
    (.one 0 2 (.one 1 0 (.one 2 3 (.one 7 2 (.two 3 4 8 (.two 5 6 5 .nil))))))) (.split .hat 3 5
    false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 4 (.one 4 4 (.one 5 3 (.one 6 3
    (.one 7 2 .nil))))))))) (.split .fan1 3 5 true false .reducible (.split .hat 4 5 false false
    (.hubcap (.one 0 2 (.one 1 0 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 2 (.one 6 3 (.one 7 2
    .nil))))))))) (.hubcap (.one 0 2 (.one 1 0 (.one 2 3 (.one 3 5 (.one 4 4 (.one 5 3 (.one 6 0
    (.one 7 2 .nil)))))))))))))))))

theorem hole433_ok :
    checkScript theRedpart theDruleFork [] c2holes goal433.1 goal433.2.1 goal433.2.2 hole433 =
      true := by
  decide +kernel

/-- Goal of hole 434 of the hub size 8 presentation. -/
def goal434 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr56 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 434 of the hub size 8 presentation. -/
def hole434 : Script :=
  (.similar 0 1 true)

theorem hole434_ok :
    checkScript theRedpart theDruleFork [] c2holes goal434.1 goal434.2.1 goal434.2.2 hole434 =
      true := by
  decide +kernel

/-- Goal of hole 435 of the hub size 8 presentation. -/
def goal435 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr56 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 435 of the hub size 8 presentation. -/
def hole435 : Script :=
  (.hubcap (.one 0 0 (.one 1 3 (.one 2 3 (.one 3 4 (.one 4 3 (.one 7 2 (.two 5 6 5 .nil))))))))

theorem hole435_ok :
    checkScript theRedpart theDruleFork [] c2holes goal435.1 goal435.2.1 goal435.2.2 hole435 =
      true := by
  decide +kernel

/-- Goal of hole 436 of the hub size 8 presentation. -/
def goal436 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr56 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 436 of the hub size 8 presentation. -/
def hole436 : Script :=
  (.split .spoke 6 7 false false (.hubcap (.one 0 0 (.one 1 3 (.one 3 5 (.one 5 3 (.one 6 0 (.one 7
    2 (.two 2 4 7 .nil)))))))) (.split .spoke 5 6 false false (.split .spoke 1 6 false false
    (.hubcap (.one 0 0 (.one 1 2 (.one 2 3 (.one 3 5 (.one 4 3 (.one 7 2 (.two 5 6 4 .nil))))))))
    (.split .hat 2 5 false false (.hubcap (.one 0 0 (.one 1 2 (.one 2 3 (.one 3 5 (.one 4 3 (.one 7
    2 (.two 5 6 4 .nil)))))))) (.split .fan1 1 5 true false .reducible (.split .hat 3 5 false false
    (.hubcap (.one 0 0 (.one 1 2 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 3 (.one 6 3 (.one 7 2
    .nil))))))))) (.split .fan1 3 5 true false .reducible (.split .hat 4 5 false false (.hubcap
    (.one 0 0 (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 2 (.one 7 2 (.two 5 6 4 .nil)))))))) (.hubcap
    (.one 0 0 (.one 1 3 (.one 2 4 (.one 3 5 (.one 4 3 (.one 7 2 (.two 5 6 3 .nil))))))))))))))
    (.split .hat 2 6 false false (.hubcap (.one 0 0 (.one 1 1 (.one 2 3 (.one 3 5 (.one 4 4 (.one 7
    2 (.two 5 6 5 .nil)))))))) (.split .hat 3 5 false false (.hubcap (.one 0 0 (.one 1 2 (.one 2 3
    (.one 3 4 (.one 4 4 (.one 7 2 (.two 5 6 5 .nil)))))))) (.split .fan1 3 5 true false .reducible
    (.split .spoke 1 6 false false (.hubcap (.one 0 0 (.one 2 3 (.one 3 5 (.one 7 2 (.two 1 4 5
    (.two 5 6 5 .nil))))))) (.split .fan1 1 5 true false .reducible (.split .hat 4 5 true false
    (.hubcap (.one 0 0 (.one 1 3 (.one 3 5 (.one 5 3 (.one 6 0 (.one 7 2 (.two 2 4 7 .nil))))))))
    (.split .hat 2 5 false false (.hubcap (.one 0 0 (.one 1 2 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5
    2 (.one 6 3 (.one 7 2 .nil))))))))) (.hubcap (.one 0 0 (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 3
    (.one 7 2 (.two 5 6 4 .nil)))))))))))))))))

theorem hole436_ok :
    checkScript theRedpart theDruleFork [] c2holes goal436.1 goal436.2.1 goal436.2.2 hole436 =
      true := by
  decide +kernel

/-- Goal of hole 437 of the hub size 8 presentation. -/
def goal437 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr56 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 437 of the hub size 8 presentation. -/
def hole437 : Script :=
  (.similar 0 1 true)

theorem hole437_ok :
    checkScript theRedpart theDruleFork [] c2holes goal437.1 goal437.2.1 goal437.2.2 hole437 =
      true := by
  decide +kernel

/-- Goal of hole 438 of the hub size 8 presentation. -/
def goal438 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr56 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 438 of the hub size 8 presentation. -/
def hole438 : Script :=
  (.hubcap (.one 2 2 (.one 3 4 (.one 4 3 (.one 7 2 (.two 0 1 4 (.two 5 6 5 .nil)))))))

theorem hole438_ok :
    checkScript theRedpart theDruleFork [] c2holes goal438.1 goal438.2.1 goal438.2.2 hole438 =
      true := by
  decide +kernel

/-- Goal of hole 439 of the hub size 8 presentation. -/
def goal439 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr56 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 439 of the hub size 8 presentation. -/
def hole439 : Script :=
  (.hubcap (.one 2 3 (.one 3 4 (.one 4 2 (.one 7 2 (.two 0 1 5 (.two 5 6 4 .nil)))))))

theorem hole439_ok :
    checkScript theRedpart theDruleFork [] c2holes goal439.1 goal439.2.1 goal439.2.2 hole439 =
      true := by
  decide +kernel

/-- Goal of hole 440 of the hub size 8 presentation. -/
def goal440 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr56 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr77 .pr59 (.cons .pr66 .pr79 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 440 of the hub size 8 presentation. -/
def hole440 : Script :=
  (.hubcap (.one 2 3 (.one 7 2 (.two 0 3 5 (.two 1 4 5 (.two 5 6 5 .nil))))))

theorem hole440_ok :
    checkScript theRedpart theDruleFork [] c2holes goal440.1 goal440.2.1 goal440.2.2 hole440 =
      true := by
  decide +kernel

/-- Goal of hole 441 of the hub size 8 presentation. -/
def goal441 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr56 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 441 of the hub size 8 presentation. -/
def hole441 : Script :=
  (.split .hat 2 6 false false (.hubcap (.one 1 1 (.one 2 2 (.one 4 3 (.one 7 2 (.two 0 3 7 (.two 5
    6 5 .nil))))))) (.split .fan1 1 5 true false .reducible (.split .hat 2 5 false false (.hubcap
    (.one 2 2 (.one 3 4 (.one 4 3 (.one 7 2 (.two 0 1 4 (.two 5 6 5 .nil))))))) (.split .hat 3 5
    false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 3 (.one 7 2 (.two 3 4 5 (.two 5 6 5
    .nil))))))) (.split .hat 5 5 true false .reducible (.split .hat 0 5 true false .reducible
    (.split .hat 1 5 false false (.hubcap (.one 0 1 (.one 1 3 (.one 2 3 (.one 3 4 (.one 4 2 (.one 7
    2 (.two 5 6 5 .nil)))))))) (.split .fan1 1 6 true false .reducible (.split .hat 4 5 false false
    (.hubcap (.one 0 2 (.one 1 3 (.one 2 3 (.one 3 3 (.one 4 2 (.one 5 1 (.one 6 4 (.one 7 2
    .nil))))))))) (.hubcap (.one 0 2 (.one 1 3 (.one 2 3 (.one 3 4 (.one 4 2 (.one 7 2 (.two 5 6 4
    .nil)))))))))))))))))

theorem hole441_ok :
    checkScript theRedpart theDruleFork [] c2holes goal441.1 goal441.2.1 goal441.2.2 hole441 =
      true := by
  decide +kernel

/-- Goal of hole 442 of the hub size 8 presentation. -/
def goal442 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr56 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr55 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 442 of the hub size 8 presentation. -/
def hole442 : Script :=
  (.split .fan1 3 5 true false .reducible (.split .hat 4 5 true false (.hubcap (.one 3 5 (.one 7 2
    (.two 0 1 3 (.two 2 4 7 (.two 5 6 3 .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one 2
    4 (.one 3 4 (.one 4 2 (.one 7 2 (.two 0 1 3 (.two 5 6 4 .nil))))))) (.split .spoke 1 6 false
    false (.hubcap (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 2 (.one 6 3 (.one 7 2 (.two 0 1 3
    .nil)))))))) (.split .hat 1 5 true false .reducible (.split .hat 0 5 true false .reducible
    (.split .hat 2 5 false false (.hubcap (.one 0 0 (.one 1 2 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5
    2 (.one 6 3 (.one 7 2 .nil))))))))) (.hubcap (.one 0 0 (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 3
    (.one 7 2 (.two 5 6 4 .nil)))))))))))))))

theorem hole442_ok :
    checkScript theRedpart theDruleFork [] c2holes goal442.1 goal442.2.1 goal442.2.2 hole442 =
      true := by
  decide +kernel

/-- Goal of hole 443 of the hub size 8 presentation. -/
def goal443 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr77 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 443 of the hub size 8 presentation. -/
def hole443 : Script :=
  (.split .hat 4 5 true false (.similar 0 1 true) (.split .spoke 5 6 false false (.hubcap (.one 0 3
    (.one 1 3 (.one 2 3 (.one 3 3 (.one 4 2 (.one 7 2 (.two 5 6 4 .nil)))))))) (.split .spoke 1 6
    false false (.hubcap (.one 2 2 (.one 3 3 (.one 4 3 (.one 5 2 (.one 6 3 (.one 7 2 (.two 0 1 4
    .nil)))))))) (.split .hat 1 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 3 (.one 3 3
    (.one 4 3 (.one 5 2 (.one 6 3 (.one 7 2 .nil))))))))) (.split .hat 2 5 false false (.hubcap
    (.one 0 3 (.one 1 1 (.one 2 2 (.one 3 3 (.one 4 3 (.one 5 2 (.one 6 3 (.one 7 2 .nil)))))))))
    (.hubcap (.one 0 3 (.one 1 2 (.one 2 3 (.one 3 3 (.one 4 3 (.one 7 2 (.two 5 6 4
    .nil)))))))))))))

theorem hole443_ok :
    checkScript theRedpart theDruleFork [] c2holes goal443.1 goal443.2.1 goal443.2.2 hole443 =
      true := by
  decide +kernel

/-- Goal of hole 444 of the hub size 8 presentation. -/
def goal444 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 444 of the hub size 8 presentation. -/
def hole444 : Script :=
  (.similar 0 5 false)

theorem hole444_ok :
    checkScript theRedpart theDruleFork [] c2holes goal444.1 goal444.2.1 goal444.2.2 hole444 =
      true := by
  decide +kernel

/-- Goal of hole 445 of the hub size 8 presentation. -/
def goal445 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 445 of the hub size 8 presentation. -/
def hole445 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 4 3 (.one 6 3 (.two 2 3 5 (.two 5 7 6 .nil)))))))

theorem hole445_ok :
    checkScript theRedpart theDruleFork [] c2holes goal445.1 goal445.2.1 goal445.2.2 hole445 =
      true := by
  decide +kernel

/-- Goal of hole 446 of the hub size 8 presentation. -/
def goal446 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 446 of the hub size 8 presentation. -/
def hole446 : Script :=
  (.hubcap (.one 2 0 (.one 3 3 (.one 4 3 (.one 6 3 (.two 0 1 5 (.two 5 7 6 .nil)))))))

theorem hole446_ok :
    checkScript theRedpart theDruleFork [] c2holes goal446.1 goal446.2.1 goal446.2.2 hole446 =
      true := by
  decide +kernel

/-- Goal of hole 447 of the hub size 8 presentation. -/
def goal447 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 447 of the hub size 8 presentation. -/
def hole447 : Script :=
  (.hubcap (.one 0 4 (.one 3 0 (.one 4 2 (.one 6 3 (.two 1 2 5 (.two 5 7 6 .nil)))))))

theorem hole447_ok :
    checkScript theRedpart theDruleFork [] c2holes goal447.1 goal447.2.1 goal447.2.2 hole447 =
      true := by
  decide +kernel

/-- Goal of hole 448 of the hub size 8 presentation. -/
def goal448 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 448 of the hub size 8 presentation. -/
def hole448 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 2 4 (.one 3 4 (.one 4 3 (.one 7 2 (.two 5 6 4 .nil))))))))

theorem hole448_ok :
    checkScript theRedpart theDruleFork [] c2holes goal448.1 goal448.2.1 goal448.2.2 hole448 =
      true := by
  decide +kernel

/-- Goal of hole 449 of the hub size 8 presentation. -/
def goal449 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr79
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 449 of the hub size 8 presentation. -/
def hole449 : Script :=
  (.hubcap (.one 4 3 (.one 7 3 (.two 0 1 5 (.two 2 3 5 (.two 5 6 4 .nil))))))

theorem hole449_ok :
    checkScript theRedpart theDruleFork [] c2holes goal449.1 goal449.2.1 goal449.2.2 hole449 =
      true := by
  decide +kernel

/-- Goal of hole 450 of the hub size 8 presentation. -/
def goal450 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr66
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 450 of the hub size 8 presentation. -/
def hole450 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 2 (.one 7 3 (.two 1 2 4 .nil))))))))

theorem hole450_ok :
    checkScript theRedpart theDruleFork [] c2holes goal450.1 goal450.2.1 goal450.2.2 hole450 =
      true := by
  decide +kernel

/-- Goal of hole 451 of the hub size 8 presentation. -/
def goal451 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr66
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 451 of the hub size 8 presentation. -/
def hole451 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 4 3 (.one 5 2 (.one 6 0 (.one 7 3 (.two 1 2 4 .nil))))))))

theorem hole451_ok :
    checkScript theRedpart theDruleFork [] c2holes goal451.1 goal451.2.1 goal451.2.2 hole451 =
      true := by
  decide +kernel

/-- Goal of hole 452 of the hub size 8 presentation. -/
def goal452 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr66
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 452 of the hub size 8 presentation. -/
def hole452 : Script :=
  (.split .hat 4 5 false false (.hubcap (.one 0 4 (.one 3 3 (.one 4 2 (.one 7 3 (.two 1 2 4 (.two 5
    6 4 .nil))))))) (.split .spoke 3 6 false true (.split .spoke 0 6 false false (.hubcap (.one 0 4
    (.one 1 2 (.one 2 2 (.one 3 4 (.one 4 2 (.one 7 2 (.two 5 6 4 .nil)))))))) (.split .spoke 1 6
    false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 0 (.one 3 4 (.one 4 2 (.one 7 3 (.two 5 6 4
    .nil)))))))) (.hubcap (.one 0 4 (.one 3 4 (.one 4 2 (.one 7 3 (.two 1 2 3 (.two 5 6 4
    .nil))))))))) (.split .spoke 0 6 false false (.similar 0 4 true) (.split .fan1 3 5 true false
    .reducible (.hubcap (.one 4 3 (.one 7 3 (.two 0 3 7 (.two 1 2 4 (.two 5 6 3 .nil))))))))))

theorem hole452_ok :
    checkScript theRedpart theDruleFork [] c2holes goal452.1 goal452.2.1 goal452.2.2 hole452 =
      true := by
  decide +kernel

/-- Goal of hole 453 of the hub size 8 presentation. -/
def goal453 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr55
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 453 of the hub size 8 presentation. -/
def hole453 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 4 (.one 4 3 (.one 7 2 (.two 5 6 4 .nil))))))))

theorem hole453_ok :
    checkScript theRedpart theDruleFork [] c2holes goal453.1 goal453.2.1 goal453.2.2 hole453 =
      true := by
  decide +kernel

/-- Goal of hole 454 of the hub size 8 presentation. -/
def goal454 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr55
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 454 of the hub size 8 presentation. -/
def hole454 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 4 (.one 3 3 (.one 4 3 (.one 7
    2 (.two 5 6 4 .nil)))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2
    2 (.one 3 3 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 2 .nil))))))))) (.split .spoke 5 7 false
    false (.hubcap (.one 0 3 (.one 1 2 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 2 (.one 7 2
    .nil))))))))) (.split .spoke 6 7 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 4 (.one 3 4
    (.one 4 3 (.one 5 2 (.one 6 0 (.one 7 2 .nil))))))))) (.split .hat 1 6 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 4 3 (.one 7 2 (.two 2 3 7 (.two 5 6 4 .nil))))))) (.split .hat 1 5
    true false (.hubcap (.one 0 3 (.one 1 2 (.one 4 3 (.one 7 2 (.two 2 3 6 (.two 5 6 4 .nil)))))))
    (.split .hat 3 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 3 (.one 4 3 (.one 7
    2 (.two 5 6 4 .nil)))))))) (.split .hat 3 5 true false (.hubcap (.one 0 3 (.one 1 1 (.one 2 3
    (.one 3 4 (.one 4 3 (.one 7 2 (.two 5 6 4 .nil)))))))) (.split .hat 4 5 false false (.hubcap
    (.one 0 3 (.one 1 2 (.one 2 3 (.one 3 3 (.one 4 2 (.one 7 2 (.two 5 6 4 .nil)))))))) (.hubcap
    (.one 0 3 (.one 1 2 (.one 4 3 (.one 7 2 (.two 2 3 7 (.two 5 6 3 .nil))))))))))))))))

theorem hole454_ok :
    checkScript theRedpart theDruleFork [] c2holes goal454.1 goal454.2.1 goal454.2.2 hole454 =
      true := by
  decide +kernel

/-- Goal of hole 455 of the hub size 8 presentation. -/
def goal455 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 455 of the hub size 8 presentation. -/
def hole455 : Script :=
  (.similar 0 4 true)

theorem hole455_ok :
    checkScript theRedpart theDruleFork [] c2holes goal455.1 goal455.2.1 goal455.2.2 hole455 =
      true := by
  decide +kernel

/-- Goal of hole 456 of the hub size 8 presentation. -/
def goal456 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr66 .pr59
    (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 456 of the hub size 8 presentation. -/
def hole456 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 1 4 (.one 4 2 (.one 7 3 (.two 2 3 4 (.two
    5 6 4 .nil))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 1 2 (.one 4 2 (.one 7
    3 (.two 2 3 5 (.two 5 6 4 .nil))))))) (.split .spoke 5 7 false false (.hubcap (.one 0 4 (.one 3
    3 (.one 4 2 (.one 5 0 (.one 6 2 (.one 7 3 (.two 1 2 5 .nil)))))))) (.split .spoke 6 7 false
    false (.hubcap (.one 0 4 (.one 3 3 (.one 4 2 (.one 5 2 (.one 6 0 (.one 7 3 (.two 1 2 5
    .nil)))))))) (.hubcap (.one 4 2 (.one 7 3 (.two 0 3 6 (.two 1 2 5 (.two 5 6 4 .nil))))))))))

theorem hole456_ok :
    checkScript theRedpart theDruleFork [] c2holes goal456.1 goal456.2.1 goal456.2.2 hole456 =
      true := by
  decide +kernel

/-- Goal of hole 457 of the hub size 8 presentation. -/
def goal457 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr66 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr55
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 457 of the hub size 8 presentation. -/
def hole457 : Script :=
  (.similar 0 4 true)

theorem hole457_ok :
    checkScript theRedpart theDruleFork [] c2holes goal457.1 goal457.2.1 goal457.2.2 hole457 =
      true := by
  decide +kernel

/-- Goal of hole 458 of the hub size 8 presentation. -/
def goal458 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons6 .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr66 .pr59
    (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons6 .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr55
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 458 of the hub size 8 presentation. -/
def hole458 : Script :=
  .reducible

theorem hole458_ok :
    checkScript theRedpart theDruleFork [] c2holes goal458.1 goal458.2.1 goal458.2.2 hole458 =
      true := by
  decide +kernel

/-- Goal of hole 459 of the hub size 8 presentation. -/
def goal459 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons6 .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons6 .pr59 .pr55
    (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons6 .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons6 .pr59 .pr55 (.cons .pr55
    .pr55 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 459 of the hub size 8 presentation. -/
def hole459 : Script :=
  .reducible

theorem hole459_ok :
    checkScript theRedpart theDruleFork [] c2holes goal459.1 goal459.2.1 goal459.2.2 hole459 =
      true := by
  decide +kernel

/-- Goal of hole 460 of the hub size 8 presentation. -/
def goal460 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons6 .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr55 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr55 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 460 of the hub size 8 presentation. -/
def hole460 : Script :=
  (.hubcap (.one 4 3 (.one 7 3 (.two 0 1 6 (.two 2 3 5 (.two 5 6 3 .nil))))))

theorem hole460_ok :
    checkScript theRedpart theDruleFork [] c2holes goal460.1 goal460.2.1 goal460.2.2 hole460 =
      true := by
  decide +kernel

/-- Goal of hole 461 of the hub size 8 presentation. -/
def goal461 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons6 .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr67 .pr55 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr55 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 461 of the hub size 8 presentation. -/
def hole461 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 3 2 (.one 4 3 (.one 7 3 (.two 1 2 5 (.two
    5 6 3 .nil))))))) (.split .hat 1 6 false false (.hubcap (.one 0 3 (.one 4 3 (.one 7 3 (.two 5 6
    3 (.two 1 2 5 (.two 1 3 5 (.two 2 3 7 .nil)))))))) (.split .hat 1 5 true false (.hubcap (.one 0
    4 (.one 1 3 (.one 2 1 (.one 3 3 (.one 4 3 (.one 7 3 (.two 5 6 3 .nil)))))))) (.split .fan1 1 5
    true false .reducible (.split .spoke 5 7 false false (.hubcap (.one 0 3 (.one 4 3 (.one 5 0
    (.one 6 2 (.one 7 3 (.two 1 2 6 (.two 1 3 7 (.two 2 3 6 .nil))))))))) (.split .spoke 6 7 false
    false (.hubcap (.one 0 3 (.one 4 3 (.one 5 2 (.one 6 0 (.one 7 3 (.two 1 2 6 (.two 1 3 7 (.two
    2 3 6 .nil))))))))) (.split .hat 3 6 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 1 (.one 3
    3 (.one 4 3 (.one 7 3 (.two 5 6 3 .nil)))))))) (.split .hat 3 5 true false (.hubcap (.one 0 3
    (.one 1 1 (.one 2 2 (.one 3 4 (.one 4 3 (.one 7 3 (.two 5 6 3 .nil)))))))) (.split .fan1 2 5
    true false .reducible (.split .hat 5 5 false false (.hubcap (.one 0 3 (.one 1 3 (.one 4 3 (.one
    7 3 (.two 2 3 5 (.two 5 6 3 .nil))))))) (.hubcap (.one 2 3 (.one 3 3 (.one 4 3 (.one 7 3 (.two
    0 1 5 (.two 5 6 3 .nil)))))))))))))))))

theorem hole461_ok :
    checkScript theRedpart theDruleFork [] c2holes goal461.1 goal461.2.1 goal461.2.2 hole461 =
      true := by
  decide +kernel

/-- Goal of hole 462 of the hub size 8 presentation. -/
def goal462 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 462 of the hub size 8 presentation. -/
def hole462 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3
    .nil)))))))))

theorem hole462_ok :
    checkScript theRedpart theDruleFork [] c2holes goal462.1 goal462.2.1 goal462.2.2 hole462 =
      true := by
  decide +kernel

/-- Goal of hole 463 of the hub size 8 presentation. -/
def goal463 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 463 of the hub size 8 presentation. -/
def hole463 : Script :=
  (.hubcap (.one 4 2 (.one 5 0 (.one 6 3 (.one 7 4 (.two 0 1 6 (.two 2 3 5 .nil)))))))

theorem hole463_ok :
    checkScript theRedpart theDruleFork [] c2holes goal463.1 goal463.2.1 goal463.2.2 hole463 =
      true := by
  decide +kernel

/-- Goal of hole 464 of the hub size 8 presentation. -/
def goal464 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr79
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 464 of the hub size 8 presentation. -/
def hole464 : Script :=
  (.hubcap (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4 (.two 0 1 5 (.two 2 3 5 .nil)))))))

theorem hole464_ok :
    checkScript theRedpart theDruleFork [] c2holes goal464.1 goal464.2.1 goal464.2.2 hole464 =
      true := by
  decide +kernel

/-- Goal of hole 465 of the hub size 8 presentation. -/
def goal465 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr66 .pr79 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 465 of the hub size 8 presentation. -/
def hole465 : Script :=
  (.hubcap (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.two 0 1 6 (.two 2 7 5 .nil)))))))

theorem hole465_ok :
    checkScript theRedpart theDruleFork [] c2holes goal465.1 goal465.2.1 goal465.2.2 hole465 =
      true := by
  decide +kernel

/-- Goal of hole 466 of the hub size 8 presentation. -/
def goal466 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr56
    (.cons .pr66 .pr56 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 466 of the hub size 8 presentation. -/
def hole466 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 4 (.one 4 3 (.one 5
    0 (.one 6 3 (.one 7 3 .nil))))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 2
    (.one 2 2 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4 .nil))))))))) (.split .hat 1 6
    false false (.hubcap (.one 0 3 (.one 1 2 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4 (.two 2 3 5
    .nil)))))))) (.split .hat 1 5 true false (.hubcap (.one 0 3 (.one 4 3 (.one 5 0 (.one 7 4 (.two
    1 6 5 (.two 2 3 5 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 4
    3 (.one 5 0 (.one 6 3 (.one 7 4 (.two 2 3 5 .nil)))))))) (.hubcap (.one 0 2 (.one 1 4 (.one 2 2
    (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 2 (.one 7 3 .nil))))))))))))))

theorem hole466_ok :
    checkScript theRedpart theDruleFork [] c2holes goal466.1 goal466.2.1 goal466.2.2 hole466 =
      true := by
  decide +kernel

/-- Goal of hole 467 of the hub size 8 presentation. -/
def goal467 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56
    (.cons .pr66 .pr56 (.cons .pr55 .pr69 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 467 of the hub size 8 presentation. -/
def hole467 : Script :=
  (.hubcap (.one 4 2 (.one 5 0 (.one 6 3 (.one 7 4 (.two 0 1 5 (.two 2 3 6 .nil)))))))

theorem hole467_ok :
    checkScript theRedpart theDruleFork [] c2holes goal467.1 goal467.2.1 goal467.2.2 hole467 =
      true := by
  decide +kernel

/-- Goal of hole 468 of the hub size 8 presentation. -/
def goal468 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56
    (.cons .pr66 .pr56 (.cons .pr55 .pr55 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 468 of the hub size 8 presentation. -/
def hole468 : Script :=
  (.split .fan1 3 5 true false .reducible (.split .hat 7 5 false false (.hubcap (.one 4 3 (.one 5 0
    (.one 6 2 (.one 7 3 (.two 0 1 5 (.two 2 3 7 .nil))))))) (.split .fan1 6 5 true false .reducible
    (.split .hat 0 5 false false (.hubcap (.one 0 3 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 2 (.one 7
    3 (.two 1 2 5 .nil)))))))) (.split .spoke 0 6 false false (.split .spoke 2 6 false false
    (.hubcap (.one 0 4 (.one 1 0 (.one 2 4 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3
    .nil))))))))) (.split .hat 1 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 4 3 (.one 5 0
    (.one 6 3 (.one 7 3 (.two 2 3 7 .nil)))))))) (.split .hat 2 5 false false (.hubcap (.one 0 4
    (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3 (.two 1 2 3 .nil)))))))) (.hubcap (.one 0 3
    (.one 1 1 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3 (.two 2 3 7 .nil))))))))))) (.split .fan1 0 5
    true false .reducible (.split .spoke 2 6 false false (.hubcap (.one 4 3 (.one 5 0 (.one 6 3
    (.one 7 4 (.two 0 1 5 (.two 2 3 5 .nil))))))) (.hubcap (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4
    (.two 0 2 5 (.two 1 3 5 .nil))))))))))))))

theorem hole468_ok :
    checkScript theRedpart theDruleFork [] c2holes goal468.1 goal468.2.1 goal468.2.2 hole468 =
      true := by
  decide +kernel

/-- Goal of hole 469 of the hub size 8 presentation. -/
def goal469 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 469 of the hub size 8 presentation. -/
def hole469 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 4 3 (.one 7 3 (.two 2 3 6 (.two 5 6 6 .nil)))))))

theorem hole469_ok :
    checkScript theRedpart theDruleFork [] c2holes goal469.1 goal469.2.1 goal469.2.2 hole469 =
      true := by
  decide +kernel

/-- Goal of hole 470 of the hub size 8 presentation. -/
def goal470 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr55
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr55 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 470 of the hub size 8 presentation. -/
def hole470 : Script :=
  (.hubcap (.one 4 2 (.one 7 3 (.two 0 1 5 (.two 2 3 5 (.two 5 6 5 .nil))))))

theorem hole470_ok :
    checkScript theRedpart theDruleFork [] c2holes goal470.1 goal470.2.1 goal470.2.2 hole470 =
      true := by
  decide +kernel

/-- Goal of hole 471 of the hub size 8 presentation. -/
def goal471 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr55
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr55 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 471 of the hub size 8 presentation. -/
def hole471 : Script :=
  (.hubcap (.one 4 2 (.one 7 3 (.two 0 1 6 (.two 2 3 5 (.two 5 6 4 .nil))))))

theorem hole471_ok :
    checkScript theRedpart theDruleFork [] c2holes goal471.1 goal471.2.1 goal471.2.2 hole471 =
      true := by
  decide +kernel

/-- Goal of hole 472 of the hub size 8 presentation. -/
def goal472 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr69 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 472 of the hub size 8 presentation. -/
def hole472 : Script :=
  (.hubcap (.one 4 2 (.one 6 3 (.two 0 1 6 (.two 2 3 5 (.two 5 7 4 .nil))))))

theorem hole472_ok :
    checkScript theRedpart theDruleFork [] c2holes goal472.1 goal472.2.1 goal472.2.2 hole472 =
      true := by
  decide +kernel

/-- Goal of hole 473 of the hub size 8 presentation. -/
def goal473 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr79 (.cons .pr67 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr69 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 473 of the hub size 8 presentation. -/
def hole473 : Script :=
  (.hubcap (.one 4 3 (.one 6 3 (.two 0 1 4 (.two 2 3 6 (.two 5 7 4 .nil))))))

theorem hole473_ok :
    checkScript theRedpart theDruleFork [] c2holes goal473.1 goal473.2.1 goal473.2.2 hole473 =
      true := by
  decide +kernel

/-- Goal of hole 474 of the hub size 8 presentation. -/
def goal474 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr79
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr69 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 474 of the hub size 8 presentation. -/
def hole474 : Script :=
  (.hubcap (.one 4 3 (.one 6 3 (.two 0 1 5 (.two 2 3 5 (.two 5 7 4 .nil))))))

theorem hole474_ok :
    checkScript theRedpart theDruleFork [] c2holes goal474.1 goal474.2.1 goal474.2.2 hole474 =
      true := by
  decide +kernel

/-- Goal of hole 475 of the hub size 8 presentation. -/
def goal475 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr66 .pr79 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr69 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 475 of the hub size 8 presentation. -/
def hole475 : Script :=
  (.hubcap (.one 2 2 (.one 3 2 (.one 4 3 (.one 6 3 (.two 0 1 6 (.two 5 7 4 .nil)))))))

theorem hole475_ok :
    checkScript theRedpart theDruleFork [] c2holes goal475.1 goal475.2.1 goal475.2.2 hole475 =
      true := by
  decide +kernel

/-- The goals of the holes of part 12. -/
def part12Holes : List ScriptGoal :=
  [goal433, goal434, goal435, goal436, goal437, goal438, goal439, goal440, goal441, goal442,
    goal443, goal444, goal445, goal446, goal447, goal448, goal449, goal450, goal451, goal452,
    goal453, goal454, goal455, goal456, goal457, goal458, goal459, goal460, goal461, goal462,
    goal463, goal464, goal465, goal466, goal467, goal468, goal469, goal470, goal471, goal472,
    goal473, goal474, goal475]

theorem part12Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part12Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole433_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole434_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole435_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole436_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole437_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole438_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole439_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole440_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole441_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole442_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole443_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole444_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole445_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole446_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole447_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole448_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole449_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole450_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole451_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole452_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole453_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole454_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole455_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole456_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole457_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole458_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole459_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole460_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole461_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole462_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole463_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole464_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole465_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole466_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole467_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole468_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole469_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole470_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole471_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole472_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole473_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole474_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole475_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
