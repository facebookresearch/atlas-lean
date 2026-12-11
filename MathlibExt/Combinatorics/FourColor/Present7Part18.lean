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
# Presentation for hub size 7, part 18

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 595 of the hub size 7 presentation. -/
def goal595 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr56 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons
    .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr55 (.cons .pr66 .pr66 (.cons .pr66 .pr56 (.cons
    .pr67 .pr69 (.cons .pr77 .pr55 .nil))))))))

/-- Hole 595 of the hub size 7 presentation. -/
def hole595 : Script :=
  (.split .fan1 2 6 true false .reducible (.split .fan1 3 5 true false .reducible (.split .spoke 5
    6 true false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.two 3 5 2 (.two 4 6 3 .nil)))))) (.split
    .hat 4 5 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.one 3 1 (.one 4 0 (.one 5 1 (.one
    6 2 .nil)))))))) (.split .fan2 1 5 true false .reducible (.split .hat 5 6 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 2 (.one 4 1 (.one 5 0 (.one 6 2 .nil)))))))) (.split .hat
    0 5 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 2 (.one 4 1 (.two 5 6 2
    .nil))))))) (.split .fan2 6 5 true false .reducible (.split .fan1 1 5 false false (.hubcap
    (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 2 (.one 4 1 (.one 5 1 (.one 6 2 .nil)))))))) (.split
    .fan1 3 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.one 3 2 (.one 4 1 (.one 5 1
    (.one 6 2 .nil)))))))) (.split .fan1 4 5 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1
    (.one 3 1 (.one 4 1 (.one 5 1 (.one 6 2 .nil)))))))) (.hubcap (.one 0 2 (.one 1 2 (.one 2 1
    (.one 3 2 (.one 4 1 (.two 5 6 2 .nil))))))))))))))))))

theorem hole595_ok :
    checkScript theRedpart theDruleFork [] c2holes goal595.1 goal595.2.1 goal595.2.2 hole595 =
      true := by
  decide +kernel

/-- Goal of hole 596 of the hub size 7 presentation. -/
def goal596 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr56 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr67 .pr56 (.cons
    .pr67 .pr69 (.cons .pr66 .pr55 .nil))))))))

/-- Hole 596 of the hub size 7 presentation. -/
def hole596 : Script :=
  (.split .spoke 5 6 true false .reducible (.split .hat 0 5 true false .reducible (.hubcap (.one 0
    2 (.one 3 1 (.one 4 1 (.one 5 2 (.one 6 1 (.two 1 2 3 .nil)))))))))

theorem hole596_ok :
    checkScript theRedpart theDruleFork [] c2holes goal596.1 goal596.2.1 goal596.2.2 hole596 =
      true := by
  decide +kernel

/-- Goal of hole 597 of the hub size 7 presentation. -/
def goal597 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr56 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr55 (.cons .pr67 .pr69 (.cons .pr67 .pr56 (.cons
    .pr67 .pr69 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 597 of the hub size 7 presentation. -/
def hole597 : Script :=
  (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 3 1 (.one 6 2 (.two 1 2 4 (.two 4 5 1
    .nil)))))) (.split .hat 0 5 true false .reducible (.split .spoke 5 6 false false (.hubcap (.one
    0 2 (.one 5 2 (.one 6 1 (.two 1 2 4 (.two 3 4 1 .nil)))))) (.split .spoke 3 6 false true
    (.split .spoke 4 6 false false (.hubcap (.one 0 2 (.one 3 0 (.one 4 0 (.two 1 2 4 (.two 5 6 4
    .nil)))))) (.hubcap (.one 0 2 (.one 3 0 (.one 4 0 (.two 1 2 4 (.two 5 6 4 .nil))))))) (.split
    .spoke 4 6 false false (.similar 0 6 true) (.split .hat 4 5 true false .reducible (.split .fan1
    3 5 true false .reducible (.split .fan1 4 5 true false .reducible (.hubcap (.one 0 2 (.one 3 0
    (.one 4 0 (.two 1 2 4 (.two 5 6 4 .nil))))))))))))))

theorem hole597_ok :
    checkScript theRedpart theDruleFork [] c2holes goal597.1 goal597.2.1 goal597.2.2 hole597 =
      true := by
  decide +kernel

/-- Goal of hole 598 of the hub size 7 presentation. -/
def goal598 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr56 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55
    .pr59 (.cons .pr77 .pr69 (.cons7 .pr55 .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr56 (.cons
    .pr67 .pr69 (.cons .pr67 .pr55 .nil))))))), (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons7 .pr55
    .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr69 (.cons .pr67 .pr55
    .nil))))))))

/-- Hole 598 of the hub size 7 presentation. -/
def hole598 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.two 3 4 2 (.two 5 6 4
    .nil)))))) (.split .spoke 4 6 false false (.hubcap (.one 0 2 (.one 3 0 (.one 4 2 (.two 1 2 2
    (.two 5 6 4 .nil)))))) (.split .spoke 6 6 true false (.hubcap (.one 0 2 (.one 3 1 (.one 4 1
    (.two 1 2 2 (.two 5 6 4 .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 5 1
    (.one 6 2 (.two 1 2 2 (.two 3 4 3 .nil)))))) (.split .hat 0 5 false false (.similar 0 6 true)
    (.split .hat 4 5 true false .reducible (.split .fan2 6 5 true false .reducible (.hubcap (.one 0
    2 (.one 1 2 (.one 2 1 (.one 5 0 (.one 6 4 (.two 3 4 1 .nil))))))))))))))

theorem hole598_ok :
    checkScript theRedpart theDruleFork [] c2holes goal598.1 goal598.2.1 goal598.2.2 hole598 =
      true := by
  decide +kernel

/-- Goal of hole 599 of the hub size 7 presentation. -/
def goal599 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr56 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55
    .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons7 .pr55 .pr69
    .pr59 (.cons .pr77 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr69 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 599 of the hub size 7 presentation. -/
def hole599 : Script :=
  (.hubcap (.one 2 0 (.two 0 3 4 (.two 1 4 1 (.two 5 6 5 .nil)))))

theorem hole599_ok :
    checkScript theRedpart theDruleFork [] c2holes goal599.1 goal599.2.1 goal599.2.2 hole599 =
      true := by
  decide +kernel

/-- Goal of hole 600 of the hub size 7 presentation. -/
def goal600 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr56 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55
    .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons7 .pr55 .pr69
    .pr59 (.cons .pr66 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr69 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 600 of the hub size 7 presentation. -/
def hole600 : Script :=
  (.split .fan2 1 5 true false (.hubcap (.one 1 0 (.one 2 0 (.two 5 6 5 (.two 0 3 4 (.two 0 4 4
    (.two 3 4 3 .nil))))))) (.split .spoke 5 6 true false (.split .hat 0 5 false false (.similar 0
    6 true) (.hubcap (.one 2 1 (.two 0 1 3 (.two 3 5 1 (.two 4 6 5 .nil)))))) (.split .spoke 6 6
    false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.two 3 4 3 (.two 5 6 3 .nil)))))) (.split
    .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 0 (.one 4 1 (.one 5 2
    (.one 6 2 .nil)))))))) (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 1 (.one 5 2 (.two 4 6 2
    .nil)))))))))))

theorem hole600_ok :
    checkScript theRedpart theDruleFork [] c2holes goal600.1 goal600.2.1 goal600.2.2 hole600 =
      true := by
  decide +kernel

/-- Goal of hole 601 of the hub size 7 presentation. -/
def goal601 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr56 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55
    .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr55
    (.cons .pr77 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr69 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 601 of the hub size 7 presentation. -/
def hole601 : Script :=
  (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 3 1 (.one 4 0 (.two 1 2 3 (.two 5 6 4
    .nil)))))) (.split .spoke 5 6 false false (.split .spoke 4 6 false false (.hubcap (.one 0 3
    (.one 1 2 (.one 3 0 (.one 4 0 (.one 5 2 (.two 2 6 3 .nil))))))) (.split .hat 1 6 false false
    (.hubcap (.one 0 3 (.one 1 1 (.one 3 1 (.one 4 0 (.one 5 2 (.two 2 6 3 .nil))))))) (.split
    .fan1 1 6 true false .reducible (.split .hat 5 6 true false (.hubcap (.one 0 3 (.one 1 2 (.one
    3 1 (.one 4 0 (.one 5 1 (.two 2 6 3 .nil))))))) (.split .hat 0 5 false false (.hubcap (.one 0 2
    (.one 1 1 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 2 (.one 6 1 .nil)))))))) (.hubcap (.one 0 3
    (.one 1 2 (.one 2 0 (.one 3 1 (.one 4 0 (.one 5 2 (.one 6 2 .nil))))))))))))) (.split .hat 0 5
    false false (.similar 0 6 true) (.split .hat 1 6 true false .reducible (.split .fan1 2 5 true
    false .reducible (.split .fan1 6 6 true false .reducible (.hubcap (.one 0 3 (.one 1 1 (.one 2 0
    (.one 5 1 (.one 6 4 (.two 3 4 1 .nil)))))))))))))

theorem hole601_ok :
    checkScript theRedpart theDruleFork [] c2holes goal601.1 goal601.2.1 goal601.2.2 hole601 =
      true := by
  decide +kernel

/-- Goal of hole 602 of the hub size 7 presentation. -/
def goal602 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr56 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr55 (.cons .pr66 .pr69 (.cons .pr67 .pr56 (.cons
    .pr67 .pr69 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 602 of the hub size 7 presentation. -/
def hole602 : Script :=
  (.split .spoke 5 6 true false (.split .hat 0 5 false false (.similar 1 6 true) (.hubcap (.one 3 0
    (.one 6 4 (.two 4 5 1 (.two 0 1 4 (.two 0 2 4 (.two 1 2 3 .nil)))))))) (.split .spoke 6 6 false
    false (.hubcap (.one 0 2 (.one 3 1 (.one 4 1 (.two 1 2 3 (.two 5 6 3 .nil)))))) (.split .spoke
    4 6 true false (.hubcap (.one 5 2 (.two 0 2 4 (.two 1 3 2 (.two 4 6 2 .nil))))) (.split .hat 0
    5 false false (.similar 0 6 true) (.split .fan1 2 5 true false .reducible (.split .fan1 6 6
    true false .reducible (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 1 (.one 5 2
    (.one 6 2 .nil))))))))))))))

theorem hole602_ok :
    checkScript theRedpart theDruleFork [] c2holes goal602.1 goal602.2.1 goal602.2.2 hole602 =
      true := by
  decide +kernel

/-- Goal of hole 603 of the hub size 7 presentation. -/
def goal603 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr69 (.cons .pr67 .pr69 (.cons .pr67 .pr69 (.cons .pr67 .pr69 (.cons .pr67 .pr56 (.cons
    .pr67 .pr69 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 603 of the hub size 7 presentation. -/
def hole603 : Script :=
  (.similar 0 6 true)

theorem hole603_ok :
    checkScript theRedpart theDruleFork [] c2holes goal603.1 goal603.2.1 goal603.2.2 hole603 =
      true := by
  decide +kernel

/-- Goal of hole 604 of the hub size 7 presentation. -/
def goal604 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons .pr67 .pr69 (.cons .pr67 .pr69 (.cons .pr77 .pr69 (.cons .pr67 .pr56 (.cons
    .pr67 .pr69 (.cons .pr77 .pr55 .nil))))))))

/-- Hole 604 of the hub size 7 presentation. -/
def hole604 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 4 0 (.one 5 0 (.one 6 4 (.two 2
    3 2 .nil))))))) (.split .spoke 1 6 false false (.split .spoke 2 6 false false (.hubcap (.one 0
    2 (.one 1 1 (.one 2 0 (.one 3 2 (.one 4 0 (.one 5 1 (.one 6 4 .nil)))))))) (.split .spoke 5 6
    false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 0 (.one 3 4 (.one 4 0 (.two 5 6 3 .nil)))))))
    (.hubcap (.one 0 2 (.one 1 1 (.one 2 0 (.one 3 2 (.one 4 0 (.one 5 1 (.one 6 4 .nil))))))))))
    (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 3 2 (.one 4 0 (.two 1 2 3 (.two 5 6 3
    .nil)))))) (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 1
    (.one 4 0 (.two 5 6 4 .nil))))))) (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 1 (.one 4 0
    (.two 5 6 4 .nil)))))))))))

theorem hole604_ok :
    checkScript theRedpart theDruleFork [] c2holes goal604.1 goal604.2.1 goal604.2.2 hole604 =
      true := by
  decide +kernel

/-- Goal of hole 605 of the hub size 7 presentation. -/
def goal605 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons .pr67 .pr69 (.cons .pr67 .pr69 (.cons .pr66 .pr69 (.cons .pr67 .pr56 (.cons
    .pr67 .pr69 (.cons .pr77 .pr55 .nil))))))))

/-- Hole 605 of the hub size 7 presentation. -/
def hole605 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 0 2 (.one 5 0 (.two 4 6 5 (.two 1 2 3 (.two 1 3 2
    (.two 2 3 2 .nil))))))) (.split .spoke 5 6 false false (.split .spoke 1 6 false false (.hubcap
    (.one 0 2 (.two 1 2 2 (.two 3 4 3 (.two 5 6 3 .nil))))) (.split .spoke 2 6 false false (.hubcap
    (.one 0 2 (.two 1 2 2 (.two 3 4 3 (.two 5 6 3 .nil))))) (.hubcap (.one 0 2 (.one 1 2 (.one 2 1
    (.one 3 0 (.one 4 0 (.one 5 1 (.one 6 3 .nil)))))))))) (.split .hat 4 5 true false .reducible
    (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 5 0 (.one 6 4 (.two
    3 4 2 .nil))))))) (.hubcap (.one 0 2 (.one 5 0 (.one 6 4 (.two 1 2 3 (.two 3 4 1 .nil))))))))))

theorem hole605_ok :
    checkScript theRedpart theDruleFork [] c2holes goal605.1 goal605.2.1 goal605.2.2 hole605 =
      true := by
  decide +kernel

/-- Goal of hole 606 of the hub size 7 presentation. -/
def goal606 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons .pr67 .pr69 (.cons .pr67 .pr69
    (.cons .pr67 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr69 (.cons6 .pr55 .pr56 .nil))))))),
    (.cons .pr55 .pr55 (.cons .pr67 .pr69 (.cons .pr67 .pr69 (.cons .pr67 .pr69 (.cons .pr67 .pr56
    (.cons .pr67 .pr69 (.cons6 .pr55 .pr56 .nil))))))))

/-- Hole 606 of the hub size 7 presentation. -/
def hole606 : Script :=
  .reducible

theorem hole606_ok :
    checkScript theRedpart theDruleFork [] c2holes goal606.1 goal606.2.1 goal606.2.2 hole606 =
      true := by
  decide +kernel

/-- Goal of hole 607 of the hub size 7 presentation. -/
def goal607 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons .pr67 .pr69 (.cons .pr67 .pr69 (.cons .pr67 .pr69 (.cons .pr67 .pr56 (.cons
    .pr66 .pr69 (.cons6 .pr55 .pr79 .nil))))))))

/-- Hole 607 of the hub size 7 presentation. -/
def hole607 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 5 1 (.one 6 4 (.two 2 3 2 (.two
    2 4 1 (.two 3 4 2 .nil)))))))) (.split .hat 1 6 true false .reducible (.split .spoke 2 6 false
    false (.hubcap (.one 0 3 (.one 1 1 (.one 2 0 (.one 5 1 (.one 6 4 (.two 3 4 1 .nil)))))))
    (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 0 (.one 5 1 (.one 6 4 (.two
    3 4 1 .nil))))))) (.hubcap (.one 0 3 (.one 1 1 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 1 (.one 6
    4 .nil))))))))))))

theorem hole607_ok :
    checkScript theRedpart theDruleFork [] c2holes goal607.1 goal607.2.1 goal607.2.2 hole607 =
      true := by
  decide +kernel

/-- Goal of hole 608 of the hub size 7 presentation. -/
def goal608 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons .pr67 .pr69 (.cons .pr77 .pr69 (.cons .pr67 .pr69 (.cons .pr67 .pr56 (.cons
    .pr77 .pr69 (.cons6 .pr55 .pr79 .nil))))))))

/-- Hole 608 of the hub size 7 presentation. -/
def hole608 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 5 2 (.one 6 2 (.two 3
    4 1 .nil))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 5 2 (.one 6 2 (.two 3 4 1
    .nil))))))))

theorem hole608_ok :
    checkScript theRedpart theDruleFork [] c2holes goal608.1 goal608.2.1 goal608.2.2 hole608 =
      true := by
  decide +kernel

/-- Goal of hole 609 of the hub size 7 presentation. -/
def goal609 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons .pr67 .pr69 (.cons .pr66 .pr69 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons
    .pr77 .pr69 (.cons6 .pr55 .pr79 .nil))))))))

/-- Hole 609 of the hub size 7 presentation. -/
def hole609 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 5 2 (.one 6 2 (.two 3 4 1 .nil)))))))

theorem hole609_ok :
    checkScript theRedpart theDruleFork [] c2holes goal609.1 goal609.2.1 goal609.2.2 hole609 =
      true := by
  decide +kernel

/-- Goal of hole 610 of the hub size 7 presentation. -/
def goal610 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons .pr67 .pr69 (.cons .pr66 .pr69 (.cons .pr67 .pr66 (.cons .pr67 .pr56 (.cons
    .pr77 .pr69 (.cons6 .pr55 .pr79 .nil))))))))

/-- Hole 610 of the hub size 7 presentation. -/
def hole610 : Script :=
  (.split .fan1 5 5 false false (.hubcap (.one 0 3 (.one 5 1 (.one 6 2 (.two 1 2 2 (.two 3 4 2
    .nil)))))) (.split .fan2 5 5 false false (.hubcap (.one 0 3 (.one 5 1 (.one 6 2 (.two 1 2 2
    (.two 3 4 2 .nil)))))) (.split .spoke 1 6 false false (.split .spoke 3 6 false false (.hubcap
    (.one 0 3 (.one 1 1 (.one 2 0 (.one 3 2 (.one 4 0 (.one 5 2 (.one 6 2 .nil)))))))) (.split
    .spoke 4 6 true false (.hubcap (.one 0 3 (.one 1 1 (.one 2 0 (.one 3 2 (.one 4 0 (.one 5 2
    (.one 6 2 .nil)))))))) (.split .hat 1 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 4 1
    (.one 5 2 (.one 6 2 (.two 2 3 2 .nil))))))) (.split .hat 2 6 true false (.hubcap (.one 0 3
    (.one 4 1 (.one 5 2 (.one 6 2 (.two 1 2 2 (.two 1 3 1 (.two 2 3 2 .nil)))))))) (.split .hat 4 5
    false false (.hubcap (.one 0 3 (.one 1 1 (.one 4 1 (.one 5 2 (.one 6 2 (.two 2 3 1 .nil)))))))
    (.split .fan1 4 5 true false .reducible (.split .fan1 1 5 false false (.hubcap (.one 0 3 (.one
    1 0 (.one 4 1 (.one 5 2 (.one 6 2 (.two 2 3 2 .nil))))))) (.hubcap (.one 0 3 (.one 1 1 (.one 4
    1 (.one 5 2 (.one 6 2 (.two 2 3 1 .nil)))))))))))))) (.split .spoke 4 6 false false (.hubcap
    (.one 0 3 (.one 1 2 (.one 2 0 (.one 5 2 (.one 6 2 (.two 3 4 1 .nil))))))) (.split .hat 5 6 true
    false .reducible (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3
    1 (.one 4 0 (.one 5 2 (.one 6 2 .nil)))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0
    (.one 4 0 (.one 5 2 (.one 6 2 .nil))))))))))))))

theorem hole610_ok :
    checkScript theRedpart theDruleFork [] c2holes goal610.1 goal610.2.1 goal610.2.2 hole610 =
      true := by
  decide +kernel

/-- Goal of hole 611 of the hub size 7 presentation. -/
def goal611 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr69 .pr55 (.cons .pr69 .pr59 (.cons
    .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 611 of the hub size 7 presentation. -/
def hole611 : Script :=
  (.similar 0 6 true)

theorem hole611_ok :
    checkScript theRedpart theDruleFork [] c2holes goal611.1 goal611.2.1 goal611.2.2 hole611 =
      true := by
  decide +kernel

/-- Goal of hole 612 of the hub size 7 presentation. -/
def goal612 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr89 .pr55 (.cons .pr69 .pr59 (.cons
    .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 612 of the hub size 7 presentation. -/
def hole612 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 0 (.one 3 0 (.one 4 2 (.two 5 6 5 .nil)))))))

theorem hole612_ok :
    checkScript theRedpart theDruleFork [] c2holes goal612.1 goal612.2.1 goal612.2.2 hole612 =
      true := by
  decide +kernel

/-- Goal of hole 613 of the hub size 7 presentation. -/
def goal613 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr89 .pr55 (.cons .pr69 .pr59 (.cons
    .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr69 .pr69 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 613 of the hub size 7 presentation. -/
def hole613 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 4 0 (.two 2 3 2 (.two 5 6 5 .nil))))))

theorem hole613_ok :
    checkScript theRedpart theDruleFork [] c2holes goal613.1 goal613.2.1 goal613.2.2 hole613 =
      true := by
  decide +kernel

/-- Goal of hole 614 of the hub size 7 presentation. -/
def goal614 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr89 .pr55 (.cons .pr69 .pr59 (.cons
    .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr69 .pr69 (.cons .pr89 .pr59 .nil))))))))

/-- Hole 614 of the hub size 7 presentation. -/
def hole614 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 6 0 (.two 2 3 4 (.two 4 5 4 .nil))))))

theorem hole614_ok :
    checkScript theRedpart theDruleFork [] c2holes goal614.1 goal614.2.1 goal614.2.2 hole614 =
      true := by
  decide +kernel

/-- Goal of hole 615 of the hub size 7 presentation. -/
def goal615 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr89 .pr55 (.cons .pr69 .pr59 (.cons
    .pr77 .pr69 (.cons .pr67 .pr59 (.cons .pr69 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 615 of the hub size 7 presentation. -/
def hole615 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 0 (.two 3 4 2 (.two 5 6 5
    .nil)))))) (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 0 (.one 3 1
    (.one 4 1 (.two 5 6 5 .nil))))))) (.split .spoke 5 7 false false (.hubcap (.one 0 3 (.one 1 0
    (.one 2 0 (.one 3 4 (.one 4 0 (.one 5 0 (.one 6 3 .nil)))))))) (.split .spoke 5 6 true false
    (.hubcap (.one 1 0 (.one 2 0 (.one 3 2 (.two 0 4 3 (.two 5 6 5 .nil)))))) (.split .spoke 6 6
    false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 0 (.one 3 4 (.one 4 0 (.one 5 1 (.one 6 3
    .nil)))))))) (.hubcap (.one 0 3 (.one 1 0 (.one 2 0 (.one 4 0 (.one 6 3 (.two 3 5 4
    .nil))))))))))))

theorem hole615_ok :
    checkScript theRedpart theDruleFork [] c2holes goal615.1 goal615.2.1 goal615.2.2 hole615 =
      true := by
  decide +kernel

/-- Goal of hole 616 of the hub size 7 presentation. -/
def goal616 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr89 .pr55 (.cons .pr69 .pr59 (.cons
    .pr66 .pr69 (.cons .pr67 .pr79 (.cons .pr69 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 616 of the hub size 7 presentation. -/
def hole616 : Script :=
  (.hubcap (.one 1 0 (.two 0 4 3 (.two 2 3 2 (.two 5 6 5 .nil)))))

theorem hole616_ok :
    checkScript theRedpart theDruleFork [] c2holes goal616.1 goal616.2.1 goal616.2.2 hole616 =
      true := by
  decide +kernel

/-- Goal of hole 617 of the hub size 7 presentation. -/
def goal617 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr89 .pr55 (.cons .pr69 .pr59 (.cons
    .pr66 .pr69 (.cons .pr67 .pr56 (.cons .pr66 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 617 of the hub size 7 presentation. -/
def hole617 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 1 (.two 3 6 4 (.two 4 5 2
    .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 4 2 (.one 5 0
    (.one 6 4 (.two 2 3 2 .nil))))))) (.hubcap (.one 0 3 (.one 1 0 (.one 4 0 (.two 2 3 2 (.two 5 6
    5 .nil))))))))

theorem hole617_ok :
    checkScript theRedpart theDruleFork [] c2holes goal617.1 goal617.2.1 goal617.2.2 hole617 =
      true := by
  decide +kernel

/-- Goal of hole 618 of the hub size 7 presentation. -/
def goal618 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr89 .pr55 (.cons .pr69 .pr59 (.cons
    .pr66 .pr69 (.cons .pr67 .pr56 (.cons .pr79 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 618 of the hub size 7 presentation. -/
def hole618 : Script :=
  (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 4 2 (.two 2 3 3 (.two 5 6 3
    .nil)))))) (.split .fan1 6 5 true false .reducible (.split .spoke 2 6 false false (.hubcap
    (.one 0 3 (.one 1 0 (.one 2 1 (.one 6 3 (.two 3 4 3 (.two 3 5 2 (.two 4 5 2 .nil))))))))
    (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 6 3 (.two 2 3 2 (.two 4 5 2
    .nil)))))) (.hubcap (.one 0 3 (.one 1 0 (.one 6 3 (.two 2 3 3 (.two 4 5 1 .nil))))))))))

theorem hole618_ok :
    checkScript theRedpart theDruleFork [] c2holes goal618.1 goal618.2.1 goal618.2.2 hole618 =
      true := by
  decide +kernel

/-- Goal of hole 619 of the hub size 7 presentation. -/
def goal619 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr55
    (.cons .pr67 .pr55 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69
    (.cons .pr89 .pr59 .nil))))))))

/-- Hole 619 of the hub size 7 presentation. -/
def hole619 : Script :=
  (.similar 0 6 true)

theorem hole619_ok :
    checkScript theRedpart theDruleFork [] c2holes goal619.1 goal619.2.1 goal619.2.2 hole619 =
      true := by
  decide +kernel

/-- Goal of hole 620 of the hub size 7 presentation. -/
def goal620 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons6 .pr55 .pr55 (.cons .pr69 .pr59 (.cons
    .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons .pr67 .pr59 .nil))))))), (.cons .pr55
    .pr55 (.cons6 .pr55 .pr55 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr69
    .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 620 of the hub size 7 presentation. -/
def hole620 : Script :=
  .reducible

theorem hole620_ok :
    checkScript theRedpart theDruleFork [] c2holes goal620.1 goal620.2.1 goal620.2.2 hole620 =
      true := by
  decide +kernel

/-- Goal of hole 621 of the hub size 7 presentation. -/
def goal621 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55
    (.cons6 .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 621 of the hub size 7 presentation. -/
def hole621 : Script :=
  (.hubcap (.one 3 (-1) (.two 0 1 7 (.two 2 6 3 (.two 4 5 1 .nil)))))

theorem hole621_ok :
    checkScript theRedpart theDruleFork [] c2holes goal621.1 goal621.2.1 goal621.2.2 hole621 =
      true := by
  decide +kernel

/-- Goal of hole 622 of the hub size 7 presentation. -/
def goal622 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55
    (.cons6 .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr67 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69
    (.cons .pr77 .pr59 .nil))))))))

/-- Hole 622 of the hub size 7 presentation. -/
def hole622 : Script :=
  (.hubcap (.one 0 3 (.one 5 0 (.two 3 4 1 (.two 1 2 5 (.two 1 6 5 (.two 2 6 3 .nil)))))))

theorem hole622_ok :
    checkScript theRedpart theDruleFork [] c2holes goal622.1 goal622.2.1 goal622.2.2 hole622 =
      true := by
  decide +kernel

/-- Goal of hole 623 of the hub size 7 presentation. -/
def goal623 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55
    (.cons6 .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr67 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69
    (.cons .pr66 .pr59 .nil))))))))

/-- Hole 623 of the hub size 7 presentation. -/
def hole623 : Script :=
  (.split .hat 2 5 true false .reducible (.split .fan1 6 5 true false .reducible (.split .spoke 5 7
    false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 5 (-1) (.one 6 3 (.two 3 4 1
    .nil))))))) (.split .spoke 3 6 false false (.split .spoke 4 7 false false (.hubcap (.one 0 4
    (.one 1 3 (.one 2 0 (.one 3 (-1) (.one 4 0 (.one 5 1 (.one 6 3 .nil)))))))) (.split .spoke 4 6
    true false (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 (-1) (.one 4 0 (.one 5 1 (.one 6 3
    .nil)))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0
    (.one 4 0 (.one 5 0 (.one 6 3 .nil)))))))) (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0
    (.one 4 0 (.one 5 0 (.one 6 3 .nil))))))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 4
    (.one 1 3 (.one 2 0 (.one 3 0 (.one 6 3 (.two 4 5 0 .nil))))))) (.hubcap (.one 0 4 (.one 1 3
    (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3 .nil)))))))))))))

theorem hole623_ok :
    checkScript theRedpart theDruleFork [] c2holes goal623.1 goal623.2.1 goal623.2.2 hole623 =
      true := by
  decide +kernel

/-- Goal of hole 624 of the hub size 7 presentation. -/
def goal624 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr66 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 624 of the hub size 7 presentation. -/
def hole624 : Script :=
  (.split .spoke 6 6 true false (.similar 0 6 true) (.split .hat 6 5 true false .reducible (.split
    .spoke 2 8 false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 (-1) (.one 3 1 (.one 6 2 (.two 4 5
    2 .nil))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 3 (.one 3 1 (.two 2 6 2
    (.two 4 5 1 .nil)))))) (.hubcap (.one 0 3 (.one 1 3 (.one 5 0 (.two 2 6 2 (.two 3 4 2
    .nil))))))))))

theorem hole624_ok :
    checkScript theRedpart theDruleFork [] c2holes goal624.1 goal624.2.1 goal624.2.2 hole624 =
      true := by
  decide +kernel

/-- Goal of hole 625 of the hub size 7 presentation. -/
def goal625 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr79 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 625 of the hub size 7 presentation. -/
def hole625 : Script :=
  (.split .spoke 2 8 false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 (-1) (.one 5 0 (.one 6 2
    (.two 3 4 3 .nil))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 3 (.one 4 0
    (.one 5 0 (.one 6 2 (.two 2 3 2 .nil))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 3
    (.one 1 3 (.one 3 0 (.one 5 0 (.one 6 2 (.two 2 4 2 .nil))))))) (.split .spoke 2 7 false false
    (.hubcap (.one 0 3 (.one 1 3 (.one 2 (-1) (.one 5 0 (.one 6 2 (.two 3 4 3 .nil))))))) (.split
    .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 3 (.one 5 0 (.one 6 2 (.two 2 3 1 (.two 2 4 1
    (.two 3 4 3 .nil)))))))) (.hubcap (.one 0 3 (.one 1 3 (.one 2 1 (.one 3 0 (.one 4 1 (.one 5 0
    (.one 6 2 .nil)))))))))))))

theorem hole625_ok :
    checkScript theRedpart theDruleFork [] c2holes goal625.1 goal625.2.1 goal625.2.2 hole625 =
      true := by
  decide +kernel

/-- Goal of hole 626 of the hub size 7 presentation. -/
def goal626 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55
    (.cons6 .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr79 .pr69
    (.cons6 .pr59 .pr55 .nil))))))), (.cons .pr55 .pr55 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr79 .pr69 (.cons6 .pr59 .pr55 .nil))))))))

/-- Hole 626 of the hub size 7 presentation. -/
def hole626 : Script :=
  .reducible

theorem hole626_ok :
    checkScript theRedpart theDruleFork [] c2holes goal626.1 goal626.2.1 goal626.2.2 hole626 =
      true := by
  decide +kernel

/-- Goal of hole 627 of the hub size 7 presentation. -/
def goal627 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr79 .pr69 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 627 of the hub size 7 presentation. -/
def hole627 : Script :=
  (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3 .nil))))))))

theorem hole627_ok :
    checkScript theRedpart theDruleFork [] c2holes goal627.1 goal627.2.1 goal627.2.2 hole627 =
      true := by
  decide +kernel

/-- Goal of hole 628 of the hub size 7 presentation. -/
def goal628 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr67 .pr69 (.cons .pr69 .pr59 (.cons .pr79 .pr69 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 628 of the hub size 7 presentation. -/
def hole628 : Script :=
  (.split .spoke 4 7 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5
    0 (.one 6 3 .nil)))))))) (.split .spoke 3 6 false true (.split .spoke 2 7 false false (.hubcap
    (.one 0 4 (.one 1 3 (.one 2 (-1) (.one 4 0 (.one 6 3 (.two 3 5 1 .nil))))))) (.split .spoke 4 6
    false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3
    .nil)))))))) (.split .spoke 5 7 false false (.hubcap (.one 0 4 (.one 1 3 (.one 4 0 (.one 5 (-1)
    (.one 6 3 (.two 2 3 1 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 4 (.one 1 3
    (.one 2 (-1) (.one 4 0 (.one 6 3 (.two 3 5 1 .nil))))))) (.split .hat 4 5 true false .reducible
    (.split .fan1 1 6 true false .reducible (.split .fan1 2 5 true false .reducible (.split .hat 4
    6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3
    .nil)))))))) (.split .hat 6 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 1
    (.one 4 0 (.one 5 (-1) (.one 6 3 .nil)))))))) (.split .fan1 6 6 true false .reducible (.split
    .fan2 5 5 true false .reducible (.split .fan1 3 5 true false (.hubcap (.one 0 4 (.one 1 3 (.one
    2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3 .nil)))))))) (.split .fan2 3 5 false false (.hubcap
    (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3 .nil)))))))) (.hubcap
    (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3 .nil)))))))))))))))))))))
    (.split .spoke 4 6 false false (.similar 0 6 true) (.split .hat 4 5 true false .reducible
    (.hubcap (.one 0 4 (.one 1 3 (.one 6 3 (.two 2 3 0 (.two 4 5 0 .nil))))))))))

theorem hole628_ok :
    checkScript theRedpart theDruleFork [] c2holes goal628.1 goal628.2.1 goal628.2.2 hole628 =
      true := by
  decide +kernel

/-- Goal of hole 629 of the hub size 7 presentation. -/
def goal629 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr56 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr69 .pr59 (.cons
    .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 629 of the hub size 7 presentation. -/
def hole629 : Script :=
  (.similar 0 6 true)

theorem hole629_ok :
    checkScript theRedpart theDruleFork [] c2holes goal629.1 goal629.2.1 goal629.2.2 hole629 =
      true := by
  decide +kernel

/-- Goal of hole 630 of the hub size 7 presentation. -/
def goal630 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr69 .pr59 (.cons
    .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 630 of the hub size 7 presentation. -/
def hole630 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.one 3 0 (.one 4 1 (.one 5 1 (.two 1 6 6 .nil)))))))

theorem hole630_ok :
    checkScript theRedpart theDruleFork [] c2holes goal630.1 goal630.2.1 goal630.2.2 hole630 =
      true := by
  decide +kernel

/-- Goal of hole 631 of the hub size 7 presentation. -/
def goal631 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr69 .pr59 (.cons
    .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr69 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 631 of the hub size 7 presentation. -/
def hole631 : Script :=
  (.hubcap (.one 0 2 (.one 2 1 (.one 3 1 (.one 4 0 (.one 5 0 (.two 1 6 6 .nil)))))))

theorem hole631_ok :
    checkScript theRedpart theDruleFork [] c2holes goal631.1 goal631.2.1 goal631.2.2 hole631 =
      true := by
  decide +kernel

/-- Goal of hole 632 of the hub size 7 presentation. -/
def goal632 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr79 .pr59 (.cons
    .pr67 .pr69 (.cons .pr77 .pr59 (.cons .pr69 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 632 of the hub size 7 presentation. -/
def hole632 : Script :=
  (.hubcap (.one 0 2 (.one 3 0 (.one 5 0 (.two 1 2 3 (.two 4 6 5 .nil))))))

theorem hole632_ok :
    checkScript theRedpart theDruleFork [] c2holes goal632.1 goal632.2.1 goal632.2.2 hole632 =
      true := by
  decide +kernel

/-- Goal of hole 633 of the hub size 7 presentation. -/
def goal633 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr79 .pr59 (.cons
    .pr67 .pr69 (.cons .pr66 .pr59 (.cons .pr89 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 633 of the hub size 7 presentation. -/
def hole633 : Script :=
  (.hubcap (.one 0 2 (.one 5 0 (.one 6 2 (.two 1 2 3 (.two 3 4 3 .nil))))))

theorem hole633_ok :
    checkScript theRedpart theDruleFork [] c2holes goal633.1 goal633.2.1 goal633.2.2 hole633 =
      true := by
  decide +kernel

/-- The goals of the holes of part 18. -/
def part18Holes : List ScriptGoal :=
  [goal595, goal596, goal597, goal598, goal599, goal600, goal601, goal602, goal603, goal604,
    goal605, goal606, goal607, goal608, goal609, goal610, goal611, goal612, goal613, goal614,
    goal615, goal616, goal617, goal618, goal619, goal620, goal621, goal622, goal623, goal624,
    goal625, goal626, goal627, goal628, goal629, goal630, goal631, goal632, goal633]

theorem part18Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part18Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole595_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole596_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole597_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole598_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole599_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole600_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole601_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole602_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole603_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole604_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole605_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole606_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole607_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole608_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole609_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole610_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole611_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole612_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole613_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole614_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole615_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole616_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole617_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole618_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole619_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole620_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole621_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole622_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole623_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole624_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole625_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole626_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole627_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole628_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole629_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole630_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole631_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole632_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole633_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
