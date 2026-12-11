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
# Presentation for hub size 7, part 14

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 469 of the hub size 7 presentation. -/
def goal469 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr55 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr55 (.cons .pr66 .pr56 (.cons .pr77 .pr59
    (.cons .pr67 .pr69 .nil))))))))

/-- Hole 469 of the hub size 7 presentation. -/
def hole469 : Script :=
  (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 2 0 (.one 4 0 (.one 5 2 (.one 6 1 (.two 1
    3 5 .nil))))))) (.hubcap (.one 0 2 (.one 2 0 (.one 4 0 (.one 5 1 (.one 6 2 (.two 1 3 5
    .nil))))))))

theorem hole469_ok :
    checkScript theRedpart theDruleFork [] c2holes goal469.1 goal469.2.1 goal469.2.2 hole469 =
      true := by
  decide +kernel

/-- Goal of hole 470 of the hub size 7 presentation. -/
def goal470 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr56 .pr59 (.cons .pr79
    .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr55 (.cons .pr66 .pr56 (.cons .pr66 .pr59
    (.cons .pr67 .pr69 .nil))))))))

/-- Hole 470 of the hub size 7 presentation. -/
def hole470 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.one 4 1 (.two 1 3 5 (.two 5 6 2 .nil))))))

theorem hole470_ok :
    checkScript theRedpart theDruleFork [] c2holes goal470.1 goal470.2.1 goal470.2.2 hole470 =
      true := by
  decide +kernel

/-- Goal of hole 471 of the hub size 7 presentation. -/
def goal471 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr77 .pr55 (.cons .pr66 .pr56 (.cons .pr66 .pr59
    (.cons .pr67 .pr69 .nil))))))))

/-- Hole 471 of the hub size 7 presentation. -/
def hole471 : Script :=
  (.split .spoke 6 6 true false (.hubcap (.one 0 2 (.one 1 3 (.one 2 0 (.one 3 1 (.one 4 1 (.two 5
    6 3 .nil))))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.one 3 2
    (.one 6 1 (.two 4 5 3 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 2 (.one 1 2
    (.one 2 0 (.one 3 2 (.one 6 1 (.two 4 5 3 .nil))))))) (.split .hat 4 5 false false (.hubcap
    (.one 0 2 (.one 1 3 (.one 2 0 (.one 3 1 (.one 4 2 (.two 5 6 2 .nil))))))) (.split .hat 5 5
    false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 0 (.one 3 2 (.one 6 1 (.two 4 5 2 .nil)))))))
    (.hubcap (.one 0 2 (.one 1 3 (.one 2 0 (.one 3 2 (.one 4 2 (.one 5 1 (.one 6 0
    .nil)))))))))))))

theorem hole471_ok :
    checkScript theRedpart theDruleFork [] c2holes goal471.1 goal471.2.1 goal471.2.2 hole471 =
      true := by
  decide +kernel

/-- Goal of hole 472 of the hub size 7 presentation. -/
def goal472 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons6
    .pr55 .pr55 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr67 .pr59 .nil))))))), (.cons .pr55
    .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons6 .pr55 .pr55 (.cons .pr67 .pr56 (.cons .pr67
    .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 472 of the hub size 7 presentation. -/
def hole472 : Script :=
  (.split .hat 4 5 true false .reducible (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.two 1
    3 1 (.two 2 4 4 (.two 5 6 3 .nil))))) (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1
    1 (.one 2 2 (.two 3 6 2 (.two 4 5 3 .nil)))))) (.split .spoke 4 6 true false .reducible
    (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.two 3 4 1 (.two 5 6 4 .nil))))))))))

theorem hole472_ok :
    checkScript theRedpart theDruleFork [] c2holes goal472.1 goal472.2.1 goal472.2.2 hole472 =
      true := by
  decide +kernel

/-- Goal of hole 473 of the hub size 7 presentation. -/
def goal473 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons6
    .pr55 .pr66 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59 .nil))))))), (.cons .pr55
    .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons6 .pr55 .pr66 (.cons .pr67 .pr55 (.cons .pr67
    .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 473 of the hub size 7 presentation. -/
def hole473 : Script :=
  .reducible

theorem hole473_ok :
    checkScript theRedpart theDruleFork [] c2holes goal473.1 goal473.2.1 goal473.2.2 hole473 =
      true := by
  decide +kernel

/-- Goal of hole 474 of the hub size 7 presentation. -/
def goal474 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons6
    .pr55 .pr66 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr67 .pr59 .nil))))))), (.cons .pr55
    .pr69 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons6 .pr55 .pr66 (.cons .pr67 .pr66 (.cons .pr67
    .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 474 of the hub size 7 presentation. -/
def hole474 : Script :=
  (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 0 (.one 4 1 (.two 5
    6 4 .nil))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 0
    (.one 5 1 (.two 4 6 4 .nil))))))) (.split .spoke 4 6 true false .reducible (.hubcap (.one 0 2
    (.one 1 1 (.one 2 2 (.one 3 0 (.one 4 1 (.two 5 6 4 .nil))))))))))

theorem hole474_ok :
    checkScript theRedpart theDruleFork [] c2holes goal474.1 goal474.2.1 goal474.2.2 hole474 =
      true := by
  decide +kernel

/-- Goal of hole 475 of the hub size 7 presentation. -/
def goal475 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons6
    .pr55 .pr66 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr67 .pr59 .nil))))))), (.cons .pr55
    .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons6 .pr55 .pr66 (.cons .pr67 .pr66 (.cons .pr67
    .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 475 of the hub size 7 presentation. -/
def hole475 : Script :=
  (.split .hat 2 5 true false .reducible (.split .spoke 4 6 true false (.hubcap (.one 0 2 (.one 2 1
    (.one 6 2 (.two 1 3 2 (.two 4 5 3 .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one 0 2
    (.one 2 1 (.one 4 1 (.two 1 3 2 (.two 5 6 4 .nil)))))) (.hubcap (.one 0 2 (.one 2 1 (.two 1 3 2
    (.two 4 5 3 (.two 4 6 4 (.two 5 6 4 .nil))))))))))

theorem hole475_ok :
    checkScript theRedpart theDruleFork [] c2holes goal475.1 goal475.2.1 goal475.2.2 hole475 =
      true := by
  decide +kernel

/-- Goal of hole 476 of the hub size 7 presentation. -/
def goal476 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59
    .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons6 .pr55 .pr79 (.cons .pr77 .pr56 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 476 of the hub size 7 presentation. -/
def hole476 : Script :=
  (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 0 (.one 5 0 (.two 4
    6 5 .nil))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 0
    (.one 4 2 (.two 5 6 3 .nil))))))) (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 0 (.one 4 1
    (.two 5 6 4 .nil)))))))))

theorem hole476_ok :
    checkScript theRedpart theDruleFork [] c2holes goal476.1 goal476.2.1 goal476.2.2 hole476 =
      true := by
  decide +kernel

/-- Goal of hole 477 of the hub size 7 presentation. -/
def goal477 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons6 .pr55 .pr79 (.cons .pr77 .pr56 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 477 of the hub size 7 presentation. -/
def hole477 : Script :=
  (.split .hat 2 5 true false .reducible (.split .spoke 5 6 true false (.hubcap (.one 0 2 (.one 2 1
    (.two 1 3 2 (.two 4 5 3 (.two 4 6 4 (.two 5 6 4 .nil))))))) (.split .spoke 6 6 false false
    (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 2 (.one 5 0 (.one 6 2 .nil))))))))
    (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.two 3 6 3 (.two 4 5 3 .nil)))))))))

theorem hole477_ok :
    checkScript theRedpart theDruleFork [] c2holes goal477.1 goal477.2.1 goal477.2.2 hole477 =
      true := by
  decide +kernel

/-- Goal of hole 478 of the hub size 7 presentation. -/
def goal478 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr79 .pr79 (.cons .pr59 .pr59 (.cons .pr59
    .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr79 (.cons .pr67 .pr59 (.cons6 .pr55 .pr79 (.cons .pr66 .pr56 (.cons .pr67 .pr59
    (.cons .pr77 .pr59 .nil))))))))

/-- Hole 478 of the hub size 7 presentation. -/
def hole478 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.two 4 6 3 (.two 2 3 4 (.two 2 5 3 (.two 3 5 4 .nil)))))))

theorem hole478_ok :
    checkScript theRedpart theDruleFork [] c2holes goal478.1 goal478.2.1 goal478.2.2 hole478 =
      true := by
  decide +kernel

/-- Goal of hole 479 of the hub size 7 presentation. -/
def goal479 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr56 (.cons .pr67 .pr59 (.cons6 .pr55 .pr79 (.cons .pr66 .pr56 (.cons .pr67 .pr79
    (.cons .pr77 .pr59 .nil))))))))

/-- Hole 479 of the hub size 7 presentation. -/
def hole479 : Script :=
  (.hubcap (.one 0 2 (.one 1 1 (.one 5 0 (.two 2 3 4 (.two 4 6 3 .nil))))))

theorem hole479_ok :
    checkScript theRedpart theDruleFork [] c2holes goal479.1 goal479.2.1 goal479.2.2 hole479 =
      true := by
  decide +kernel

/-- Goal of hole 480 of the hub size 7 presentation. -/
def goal480 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr56 (.cons .pr67 .pr59 (.cons6 .pr55 .pr79 (.cons .pr66 .pr56 (.cons .pr67 .pr56
    (.cons .pr77 .pr59 .nil))))))))

/-- Hole 480 of the hub size 7 presentation. -/
def hole480 : Script :=
  (.split .hat 4 5 false false (.hubcap (.one 0 2 (.one 1 1 (.two 4 6 2 (.two 2 3 4 (.two 2 5 3
    (.two 3 5 4 .nil))))))) (.split .spoke 2 6 true false (.hubcap (.one 0 2 (.one 1 0 (.one 2 1
    (.one 3 3 (.one 5 1 (.two 4 6 3 .nil))))))) (.split .hat 5 5 true false (.hubcap (.one 0 2
    (.one 1 1 (.one 3 1 (.two 2 5 3 (.two 4 6 3 .nil)))))) (.split .spoke 5 6 false false (.hubcap
    (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 2 (.one 4 1 (.two 5 6 2 .nil))))))) (.hubcap (.one 0 2
    (.one 1 1 (.two 2 3 3 (.two 4 5 3 (.two 4 6 3 (.two 5 6 3 .nil)))))))))))

theorem hole480_ok :
    checkScript theRedpart theDruleFork [] c2holes goal480.1 goal480.2.1 goal480.2.2 hole480 =
      true := by
  decide +kernel

/-- Goal of hole 481 of the hub size 7 presentation. -/
def goal481 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr55 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons6 .pr55 .pr79 (.cons .pr66 .pr56 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 .nil))))))))

/-- Hole 481 of the hub size 7 presentation. -/
def hole481 : Script :=
  (.hubcap (.one 0 2 (.one 1 1 (.one 4 1 (.two 2 3 2 (.two 5 6 4 .nil))))))

theorem hole481_ok :
    checkScript theRedpart theDruleFork [] c2holes goal481.1 goal481.2.1 goal481.2.2 hole481 =
      true := by
  decide +kernel

/-- Goal of hole 482 of the hub size 7 presentation. -/
def goal482 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons6 .pr55 .pr79 (.cons .pr66 .pr56 (.cons .pr77 .pr59
    (.cons .pr66 .pr59 .nil))))))))

/-- Hole 482 of the hub size 7 presentation. -/
def hole482 : Script :=
  (.split .spoke 2 6 true false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 3 (.one 5 1 (.two 4
    6 2 .nil))))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 4 1
    (.one 6 1 (.two 3 5 3 .nil))))))) (.split .fan1 1 5 true false .reducible (.split .hat 4 5
    false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 2 (.one 4 0 (.two 5 6 3 .nil)))))))
    (.split .hat 5 6 true false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 4 1 (.one 6 2 (.two 3
    5 2 .nil))))))) (.split .hat 6 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 2
    (.one 4 1 (.two 5 6 2 .nil))))))) (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 1 (.one 4 1
    (.two 5 6 3 .nil)))))))))))))

theorem hole482_ok :
    checkScript theRedpart theDruleFork [] c2holes goal482.1 goal482.2.1 goal482.2.2 hole482 =
      true := by
  decide +kernel

/-- Goal of hole 483 of the hub size 7 presentation. -/
def goal483 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr59 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons
    .pr67 .pr55 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 483 of the hub size 7 presentation. -/
def hole483 : Script :=
  (.split .hat 5 5 true false (.similar 0 6 true) (.split .spoke 3 6 false false (.hubcap (.one 0 2
    (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 1 (.two 5 6 3 .nil))))))) (.split .hat 2 5 true false
    .reducible (.split .fan2 2 5 true false .reducible (.split .spoke 4 6 false false (.hubcap
    (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 0 (.one 5 0 (.two 4 6 5 .nil))))))) (.hubcap (.one 0 2
    (.one 1 1 (.one 2 1 (.two 3 4 3 (.two 5 6 3 .nil)))))))))))

theorem hole483_ok :
    checkScript theRedpart theDruleFork [] c2holes goal483.1 goal483.2.1 goal483.2.2 hole483 =
      true := by
  decide +kernel

/-- Goal of hole 484 of the hub size 7 presentation. -/
def goal484 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons6 .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr56 (.cons .pr67 .pr59
    (.cons .pr77 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons6 .pr55 .pr55 (.cons .pr77 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 484 of the hub size 7 presentation. -/
def hole484 : Script :=
  .reducible

theorem hole484_ok :
    checkScript theRedpart theDruleFork [] c2holes goal484.1 goal484.2.1 goal484.2.2 hole484 =
      true := by
  decide +kernel

/-- Goal of hole 485 of the hub size 7 presentation. -/
def goal485 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons6 .pr55 .pr69 (.cons .pr77 .pr55
    (.cons .pr67 .pr55 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 485 of the hub size 7 presentation. -/
def hole485 : Script :=
  (.hubcapCut (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 1 (.two 4 5 3 (.two 4 6 2 (.two 5 6 2
    .nil))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf])

theorem hole485_ok :
    checkScript theRedpart theDruleFork [] c2holes goal485.1 goal485.2.1 goal485.2.2 hole485 =
      true := by
  decide +kernel

/-- Goal of hole 486 of the hub size 7 presentation. -/
def goal486 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons6 .pr55 .pr69 (.cons .pr77 .pr69
    (.cons .pr67 .pr55 (.cons .pr77 .pr56 (.cons .pr67 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 486 of the hub size 7 presentation. -/
def hole486 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 3 0 (.one 4 4 (.one 5 0 (.two 2 6 1 .nil)))))))

theorem hole486_ok :
    checkScript theRedpart theDruleFork [] c2holes goal486.1 goal486.2.1 goal486.2.2 hole486 =
      true := by
  decide +kernel

/-- Goal of hole 487 of the hub size 7 presentation. -/
def goal487 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons6 .pr55 .pr69 (.cons .pr77 .pr69
    (.cons .pr67 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 487 of the hub size 7 presentation. -/
def hole487 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 5 0 (.one 6 1 (.two 3 4 3 .nil)))))))

theorem hole487_ok :
    checkScript theRedpart theDruleFork [] c2holes goal487.1 goal487.2.1 goal487.2.2 hole487 =
      true := by
  decide +kernel

/-- Goal of hole 488 of the hub size 7 presentation. -/
def goal488 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr55 .nil))))))), (.cons .pr55 .pr69 (.cons6 .pr55 .pr69 (.cons .pr77 .pr69
    (.cons .pr67 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr56 (.cons .pr77 .pr55 .nil))))))))

/-- Hole 488 of the hub size 7 presentation. -/
def hole488 : Script :=
  (.split .spoke 5 6 true false .reducible (.split .fan2 5 5 true false .reducible (.split .spoke 3
    6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 2 (.one 4 0 (.two 5 6 2
    .nil))))))) (.split .fan2 2 5 true false .reducible (.split .hat 2 6 false false (.hubcap (.one
    0 3 (.one 1 2 (.one 2 0 (.two 3 4 3 (.two 5 6 2 .nil)))))) (.split .hat 4 5 false false
    (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.two 3 4 2 (.two 5 6 2 .nil)))))) (.hubcap (.one 0 3
    (.one 1 2 (.one 2 0 (.one 3 2 (.one 4 1 (.two 5 6 2 .nil)))))))))))))

theorem hole488_ok :
    checkScript theRedpart theDruleFork [] c2holes goal488.1 goal488.2.1 goal488.2.2 hole488 =
      true := by
  decide +kernel

/-- Goal of hole 489 of the hub size 7 presentation. -/
def goal489 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons6 .pr55 .pr69 (.cons .pr77 .pr69
    (.cons .pr67 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr56 (.cons .pr77 .pr69 .nil))))))))

/-- Hole 489 of the hub size 7 presentation. -/
def hole489 : Script :=
  (.split .fan1 4 5 true false (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2
    1 (.two 3 4 2 (.two 5 6 2 .nil)))))) (.hubcap (.one 0 3 (.one 1 2 (.one 3 2 (.two 2 4 1 (.two 5
    6 2 .nil))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.two 3 4
    2 (.two 5 6 2 .nil)))))) (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 5 1
    (.two 2 6 1 (.two 3 4 3 .nil)))))) (.split .fan2 2 5 true false .reducible (.split .hat 2 6
    false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 1 (.one 5 1 (.two 4 6 3 .nil)))))))
    (.split .hat 4 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.two 3 4 3 (.two 5 6 1
    .nil)))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 1 (.one 5 1 (.two 4 6 3
    .nil)))))))))))))

theorem hole489_ok :
    checkScript theRedpart theDruleFork [] c2holes goal489.1 goal489.2.1 goal489.2.2 hole489 =
      true := by
  decide +kernel

/-- Goal of hole 490 of the hub size 7 presentation. -/
def goal490 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons
    .pr67 .pr55 (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 490 of the hub size 7 presentation. -/
def hole490 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 2 1 (.one 3 0 (.two 1 5 3 (.two 4 6 3
    .nil)))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 1 (.one
    4 1 (.two 5 6 4 .nil))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 1 (.one 4 1 (.two 5
    6 2 .nil)))))))))

theorem hole490_ok :
    checkScript theRedpart theDruleFork [] c2holes goal490.1 goal490.2.1 goal490.2.2 hole490 =
      true := by
  decide +kernel

/-- Goal of hole 491 of the hub size 7 presentation. -/
def goal491 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons
    .pr67 .pr55 (.cons .pr67 .pr56 (.cons .pr77 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 491 of the hub size 7 presentation. -/
def hole491 : Script :=
  (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 2 (.one 6 1 (.two 4 5
    3 .nil))))))) (.split .fan1 1 5 true false .reducible (.split .spoke 3 6 false false (.hubcap
    (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 2 (.one 4 0 (.one 5 0 (.one 6 2 .nil)))))))) (.split .hat
    2 5 true false .reducible (.split .fan2 2 5 true false .reducible (.split .spoke 4 6 false
    false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 0 (.one 4 2 (.one 5 0 (.one 6 2
    .nil)))))))) (.split .hat 2 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 5 0
    (.one 6 2 (.two 3 4 3 .nil))))))) (.split .hat 4 5 false false (.hubcap (.one 0 3 (.one 1 2
    (.one 2 1 (.one 5 0 (.one 6 2 (.two 3 4 2 .nil))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 0
    (.one 3 2 (.one 4 1 (.one 5 0 (.one 6 2 .nil))))))))))))))))

theorem hole491_ok :
    checkScript theRedpart theDruleFork [] c2holes goal491.1 goal491.2.1 goal491.2.2 hole491 =
      true := by
  decide +kernel

/-- Goal of hole 492 of the hub size 7 presentation. -/
def goal492 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons7 .pr55 .pr55 .pr59 (.cons .pr67 .pr56 (.cons .pr67
    .pr59 (.cons .pr67 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons7 .pr55 .pr55 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 492 of the hub size 7 presentation. -/
def hole492 : Script :=
  .reducible

theorem hole492_ok :
    checkScript theRedpart theDruleFork [] c2holes goal492.1 goal492.2.1 goal492.2.2 hole492 =
      true := by
  decide +kernel

/-- Goal of hole 493 of the hub size 7 presentation. -/
def goal493 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr79
    (.cons7 .pr55 .pr69 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 493 of the hub size 7 presentation. -/
def hole493 : Script :=
  (.hubcap (.one 2 0 (.two 0 3 3 (.two 1 6 4 (.two 4 5 3 .nil)))))

theorem hole493_ok :
    checkScript theRedpart theDruleFork [] c2holes goal493.1 goal493.2.1 goal493.2.2 hole493 =
      true := by
  decide +kernel

/-- Goal of hole 494 of the hub size 7 presentation. -/
def goal494 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr56
    (.cons7 .pr55 .pr69 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr67 .pr69 .nil))))))))

/-- Hole 494 of the hub size 7 presentation. -/
def hole494 : Script :=
  (.split .spoke 4 6 true false (.hubcap (.two 0 3 3 (.two 1 2 4 (.two 4 5 2 (.two 4 6 2 (.two 5 6
    3 .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 3 0 (.one 4 0 (.two 1 2 4
    (.two 5 6 3 .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 3 (.one 3 0 (.one 4 2
    (.one 5 0 (.one 6 1 (.two 1 2 4 .nil))))))) (.hubcap (.one 0 3 (.one 3 0 (.one 4 0 (.two 1 2 4
    (.two 5 6 3 .nil)))))))))

theorem hole494_ok :
    checkScript theRedpart theDruleFork [] c2holes goal494.1 goal494.2.1 goal494.2.2 hole494 =
      true := by
  decide +kernel

/-- Goal of hole 495 of the hub size 7 presentation. -/
def goal495 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr56
    (.cons7 .pr55 .pr69 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 495 of the hub size 7 presentation. -/
def hole495 : Script :=
  (.split .spoke 6 6 false false (.hubcap (.two 1 2 4 (.two 5 6 3 (.two 0 3 3 (.two 0 4 3 (.two 3 4
    1 .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one 4 0 (.two 0 3 3 (.two 1 2 4 (.two 5
    6 3 .nil))))) (.split .spoke 4 6 true false .reducible (.split .hat 1 5 true false .reducible
    (.hubcap (.one 0 2 (.one 3 0 (.one 4 0 (.two 1 2 4 (.two 5 6 4 .nil))))))))))

theorem hole495_ok :
    checkScript theRedpart theDruleFork [] c2holes goal495.1 goal495.2.1 goal495.2.2 hole495 =
      true := by
  decide +kernel

/-- Goal of hole 496 of the hub size 7 presentation. -/
def goal496 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr67 .pr56 (.cons
    .pr67 .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 496 of the hub size 7 presentation. -/
def hole496 : Script :=
  (.split .hat 1 5 true false .reducible (.split .hat 2 5 true false .reducible (.split .fan1 2 5
    true false .reducible (.split .fan1 3 5 true false .reducible (.split .spoke 4 6 true false
    (.hubcap (.one 0 2 (.one 3 1 (.one 4 1 (.two 1 2 3 (.two 5 6 3 .nil)))))) (.split .hat 5 5 true
    false (.similar 0 6 true) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2
    (.one 3 1 (.one 5 0 (.two 4 6 3 .nil))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 2
    (.one 3 1 (.one 4 1 (.one 5 2 (.one 6 1 (.two 1 2 3 .nil))))))) (.hubcap (.one 0 2 (.one 3 1
    (.one 4 0 (.two 1 2 3 (.two 5 6 4 .nil))))))))))))))

theorem hole496_ok :
    checkScript theRedpart theDruleFork [] c2holes goal496.1 goal496.2.1 goal496.2.2 hole496 =
      true := by
  decide +kernel

/-- Goal of hole 497 of the hub size 7 presentation. -/
def goal497 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr89 .pr59 (.cons
    .pr77 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 497 of the hub size 7 presentation. -/
def hole497 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.two 3 4 2 (.two 5 6 4 .nil))))))

theorem hole497_ok :
    checkScript theRedpart theDruleFork [] c2holes goal497.1 goal497.2.1 goal497.2.2 hole497 =
      true := by
  decide +kernel

/-- Goal of hole 498 of the hub size 7 presentation. -/
def goal498 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons
    .pr77 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 498 of the hub size 7 presentation. -/
def hole498 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.one 5 0 (.two 1 3 4 (.two 4 6 4 .nil))))))

theorem hole498_ok :
    checkScript theRedpart theDruleFork [] c2holes goal498.1 goal498.2.1 goal498.2.2 hole498 =
      true := by
  decide +kernel

/-- The goals of the holes of part 14. -/
def part14Holes : List ScriptGoal :=
  [goal469, goal470, goal471, goal472, goal473, goal474, goal475, goal476, goal477, goal478,
    goal479, goal480, goal481, goal482, goal483, goal484, goal485, goal486, goal487, goal488,
    goal489, goal490, goal491, goal492, goal493, goal494, goal495, goal496, goal497, goal498]

theorem part14Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part14Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole469_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole470_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole471_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole472_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole473_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole474_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole475_ok, ?_⟩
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
