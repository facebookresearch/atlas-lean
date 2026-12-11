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
# Presentation for hub size 7, part 16

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 531 of the hub size 7 presentation. -/
def goal531 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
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
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr69 .pr69 (.cons .pr67 .pr69 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr67 .pr69 (.cons .pr67 .pr79 .nil))))))))

/-- Hole 531 of the hub size 7 presentation. -/
def hole531 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 5 0 (.one 6 2 (.two 3 4 2 (.two 0 1 5 (.two 0 2 4
    (.two 1 2 4 .nil))))))) (.split .hat 4 6 false false (.hubcap (.one 6 2 (.two 0 1 5 (.two 2 3 2
    (.two 4 5 1 .nil))))) (.split .spoke 2 6 false false (.split .spoke 3 6 false false (.hubcap
    (.one 0 3 (.one 3 2 (.one 6 2 (.two 1 2 2 (.two 4 5 1 .nil)))))) (.split .fan2 2 5 true false
    .reducible (.split .spoke 5 6 true false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 5 0 (.one
    6 2 (.two 3 4 2 .nil))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2
    1 (.two 3 4 3 (.two 5 6 2 .nil)))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 5 0 (.one 6 2
    (.two 3 4 3 .nil))))))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 3 1 (.one 6
    2 (.two 1 2 3 (.two 4 5 1 .nil)))))) (.hubcap (.one 2 1 (.one 3 1 (.one 4 1 (.one 5 1 (.one 6 2
    (.two 0 1 4 .nil)))))))))))

theorem hole531_ok :
    checkScript theRedpart theDruleFork [] c2holes goal531.1 goal531.2.1 goal531.2.2 hole531 =
      true := by
  decide +kernel

/-- Goal of hole 532 of the hub size 7 presentation. -/
def goal532 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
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
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr79 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr69 .pr69 (.cons .pr77 .pr69 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr66 .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 532 of the hub size 7 presentation. -/
def hole532 : Script :=
  (.split .spoke 6 6 false false (.split .spoke 3 6 false false (.hubcap (.one 0 2 (.one 3 1 (.one
    4 1 (.two 1 2 2 (.two 5 6 4 .nil)))))) (.split .fan2 2 5 true false .reducible (.split .spoke 4
    6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 0 (.one 5 0 (.two 4 6 5
    .nil))))))) (.hubcap (.one 0 2 (.one 1 2 (.one 5 0 (.two 2 4 2 (.two 3 6 4 .nil)))))))))
    (.split .fan1 6 5 true false .reducible (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.two
    1 2 1 (.two 3 4 1 (.two 5 6 5 .nil))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0 (.one
    4 0 (.two 5 6 5 .nil))))))))))

theorem hole532_ok :
    checkScript theRedpart theDruleFork [] c2holes goal532.1 goal532.2.1 goal532.2.2 hole532 =
      true := by
  decide +kernel

/-- Goal of hole 533 of the hub size 7 presentation. -/
def goal533 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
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
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr79 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr69 .pr69 (.cons .pr77 .pr69 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr77 .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 533 of the hub size 7 presentation. -/
def hole533 : Script :=
  (.split .spoke 6 6 false false (.split .spoke 3 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one
    2 1 (.one 3 2 (.one 4 0 (.two 5 6 3 .nil))))))) (.split .fan2 2 5 true false .reducible (.split
    .spoke 4 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 0 (.one 4 2 (.one 5 0
    (.one 6 3 .nil)))))))) (.hubcap (.one 0 2 (.one 1 2 (.two 5 6 3 (.two 2 3 2 (.two 2 4 2 (.two 3
    4 3 .nil)))))))))) (.split .fan1 6 5 true false .reducible (.split .spoke 3 6 false false
    (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 4 0 (.one 6 2 (.two 3 5 3 .nil))))))) (.split
    .fan2 2 5 true false .reducible (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 2
    (.one 2 0 (.one 3 0 (.one 6 2 (.two 4 5 3 .nil))))))) (.split .hat 1 6 false false (.hubcap
    (.one 0 3 (.one 1 1 (.one 2 0 (.one 6 2 (.two 3 4 3 (.two 3 5 3 (.two 4 5 3 .nil))))))))
    (.split .hat 4 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5
    2 (.one 6 2 .nil)))))))) (.split .hat 4 5 true false (.hubcap (.one 0 3 (.one 1 2 (.one 2 0
    (.one 3 2 (.one 4 1 (.one 5 0 (.one 6 2 .nil)))))))) (.split .hat 5 6 true false (.hubcap (.one
    0 3 (.one 1 2 (.one 2 0 (.one 3 1 (.one 6 2 (.two 4 5 2 .nil))))))) (.split .hat 6 5 false
    false (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 5 1 (.one 6 2 (.two 3 4 2 .nil)))))))
    (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 5 2 (.one 6 2 (.two 3 4 1 .nil)))))))))))))))))

theorem hole533_ok :
    checkScript theRedpart theDruleFork [] c2holes goal533.1 goal533.2.1 goal533.2.2 hole533 =
      true := by
  decide +kernel

/-- Goal of hole 534 of the hub size 7 presentation. -/
def goal534 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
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
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr69 .pr69 (.cons .pr66 .pr69 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr67 .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 534 of the hub size 7 presentation. -/
def hole534 : Script :=
  (.split .spoke 3 6 false false (.split .fan1 3 5 true false .reducible (.split .spoke 6 6 false
    false (.hubcap (.one 0 2 (.one 3 1 (.two 1 2 3 (.two 4 5 1 (.two 4 6 4 (.two 5 6 4 .nil)))))))
    (.split .fan1 6 5 true false .reducible (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one
    1 2 (.one 2 0 (.one 3 1 (.one 4 0 (.one 5 2 (.one 6 2 .nil)))))))) (.split .spoke 4 6 true
    false .reducible (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 0 (.two 5 6 5
    .nil)))))))))))) (.split .hat 1 6 true false .reducible (.split .fan1 2 5 true false .reducible
    (.split .fan1 3 5 true false .reducible (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one
    1 2 (.one 2 1 (.one 3 1 (.one 4 1 (.two 5 6 3 .nil))))))) (.split .fan1 6 5 true false
    .reducible (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 1
    (.one 4 1 (.one 5 1 (.one 6 2 .nil)))))))) (.split .spoke 4 6 true false .reducible (.split
    .hat 4 5 true false .reducible (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 1 (.one 4 (-1)
    (.two 5 6 5 .nil))))))))))))))))

theorem hole534_ok :
    checkScript theRedpart theDruleFork [] c2holes goal534.1 goal534.2.1 goal534.2.2 hole534 =
      true := by
  decide +kernel

/-- Goal of hole 535 of the hub size 7 presentation. -/
def goal535 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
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
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons6 .pr55 .pr55 (.cons .pr69 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr55 .pr55 (.cons .pr69 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr67 .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 535 of the hub size 7 presentation. -/
def hole535 : Script :=
  .reducible

theorem hole535_ok :
    checkScript theRedpart theDruleFork [] c2holes goal535.1 goal535.2.1 goal535.2.2 hole535 =
      true := by
  decide +kernel

/-- Goal of hole 536 of the hub size 7 presentation. -/
def goal536 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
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
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr67 .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 536 of the hub size 7 presentation. -/
def hole536 : Script :=
  (.split .spoke 3 6 true false .reducible (.split .fan1 3 5 true false .reducible (.split .spoke 6
    6 false false (.hubcap (.one 0 3 (.one 3 0 (.two 4 5 1 (.two 1 2 5 (.two 1 6 5 (.two 2 6 3
    .nil))))))) (.split .hat 2 5 true false .reducible (.split .fan1 6 5 true false .reducible
    (.split .spoke 5 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one
    5 0 (.one 6 3 .nil)))))))) (.split .spoke 4 6 true false .reducible (.split .hat 6 5 true false
    .reducible (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3
    .nil))))))))))))))))

theorem hole536_ok :
    checkScript theRedpart theDruleFork [] c2holes goal536.1 goal536.2.1 goal536.2.2 hole536 =
      true := by
  decide +kernel

/-- Goal of hole 537 of the hub size 7 presentation. -/
def goal537 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 537 of the hub size 7 presentation. -/
def hole537 : Script :=
  (.split .hat 5 5 true false (.similar 1 6 true) (.split .spoke 2 7 false false (.hubcap (.one 0 3
    (.one 1 3 (.one 2 (-1) (.one 6 2 (.two 3 4 3 (.two 3 5 2 (.two 4 5 2 .nil)))))))) (.hubcap
    (.one 0 3 (.one 1 3 (.two 2 6 2 (.two 3 4 2 (.two 3 5 2 (.two 4 5 1 .nil)))))))))

theorem hole537_ok :
    checkScript theRedpart theDruleFork [] c2holes goal537.1 goal537.2.1 goal537.2.2 hole537 =
      true := by
  decide +kernel

/-- Goal of hole 538 of the hub size 7 presentation. -/
def goal538 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55
    .pr55 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67
    .pr59 (.cons6 .pr59 .pr55 .nil))))))), (.cons .pr55 .pr55 (.cons6 .pr55 .pr69 (.cons .pr79
    .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55 .nil))))))))

/-- Hole 538 of the hub size 7 presentation. -/
def hole538 : Script :=
  .reducible

theorem hole538_ok :
    checkScript theRedpart theDruleFork [] c2holes goal538.1 goal538.2.1 goal538.2.2 hole538 =
      true := by
  decide +kernel

/-- Goal of hole 539 of the hub size 7 presentation. -/
def goal539 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr56
    .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons6 .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 539 of the hub size 7 presentation. -/
def hole539 : Script :=
  (.split .hat 5 5 true false (.similar 0 6 true) (.split .hat 6 5 true false .reducible (.split
    .spoke 2 7 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 (-1) (.one 5 0 (.one 6 3 (.two 3 4
    1 .nil))))))) (.split .spoke 3 6 true false .reducible (.split .spoke 4 6 false false (.hubcap
    (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3 .nil)))))))) (.hubcap
    (.one 0 4 (.one 1 3 (.one 4 0 (.one 5 0 (.one 6 3 (.two 2 3 0 .nil))))))))))))

theorem hole539_ok :
    checkScript theRedpart theDruleFork [] c2holes goal539.1 goal539.2.1 goal539.2.2 hole539 =
      true := by
  decide +kernel

/-- Goal of hole 540 of the hub size 7 presentation. -/
def goal540 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons6 .pr55 .pr69 (.cons .pr89 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 540 of the hub size 7 presentation. -/
def hole540 : Script :=
  (.split .hat 5 5 true false (.similar 3 6 true) (.split .spoke 3 6 false false (.hubcap (.one 0 4
    (.one 1 3 (.one 2 (-1) (.one 4 0 (.one 6 3 (.two 3 5 1 .nil))))))) (.split .spoke 4 6 false
    false (.hubcap (.one 0 4 (.one 1 3 (.one 2 (-1) (.one 3 0 (.one 6 3 (.two 4 5 1 .nil)))))))
    (.split .hat 4 5 true false .reducible (.split .hat 4 6 false false (.hubcap (.one 0 4 (.one 1
    3 (.one 2 (-1) (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3 .nil)))))))) (.split .hat 6 5 false
    false (.hubcap (.one 0 4 (.one 1 3 (.one 2 (-1) (.one 5 (-1) (.one 6 3 (.two 3 4 2 .nil)))))))
    (.hubcap (.one 0 4 (.one 1 3 (.one 2 (-1) (.one 5 0 (.one 6 3 (.two 3 4 1 .nil)))))))))))))

theorem hole540_ok :
    checkScript theRedpart theDruleFork [] c2holes goal540.1 goal540.2.1 goal540.2.2 hole540 =
      true := by
  decide +kernel

/-- Goal of hole 541 of the hub size 7 presentation. -/
def goal541 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons6 .pr55 .pr69 (.cons .pr77 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 541 of the hub size 7 presentation. -/
def hole541 : Script :=
  (.split .spoke 3 6 true false .reducible (.split .spoke 4 6 false false (.hubcap (.one 0 4 (.one
    1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3 .nil)))))))) (.split .hat 5 5 true false
    .reducible (.split .hat 2 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 (-1) (.one 4 0
    (.one 6 3 (.two 3 5 1 .nil))))))) (.split .hat 4 5 true false .reducible (.split .fan1 1 6 true
    false .reducible (.split .fan1 2 5 true false .reducible (.split .fan1 3 5 true false
    .reducible (.split .hat 4 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one
    4 0 (.one 5 0 (.one 6 3 .nil)))))))) (.split .hat 6 5 false false (.hubcap (.one 0 4 (.one 1 3
    (.one 2 0 (.one 3 1 (.one 4 0 (.one 5 (-1) (.one 6 3 .nil)))))))) (.split .fan1 6 6 true false
    .reducible (.split .fan2 5 5 true false .reducible (.split .fan1 3 6 true false (.hubcap (.one
    0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3 .nil)))))))) (.split .fan2 3 5
    false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3
    .nil)))))))) (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3
    .nil))))))))))))))))))))))

theorem hole541_ok :
    checkScript theRedpart theDruleFork [] c2holes goal541.1 goal541.2.1 goal541.2.2 hole541 =
      true := by
  decide +kernel

/-- Goal of hole 542 of the hub size 7 presentation. -/
def goal542 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr55 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 542 of the hub size 7 presentation. -/
def hole542 : Script :=
  (.similar 0 6 true)

theorem hole542_ok :
    checkScript theRedpart theDruleFork [] c2holes goal542.1 goal542.2.1 goal542.2.2 hole542 =
      true := by
  decide +kernel

/-- Goal of hole 543 of the hub size 7 presentation. -/
def goal543 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons
    .pr89 .pr59 .nil))))))))

/-- Hole 543 of the hub size 7 presentation. -/
def hole543 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 6 0 (.two 2 3 4 (.two 4 5 4 .nil))))))

theorem hole543_ok :
    checkScript theRedpart theDruleFork [] c2holes goal543.1 goal543.2.1 goal543.2.2 hole543 =
      true := by
  decide +kernel

/-- Goal of hole 544 of the hub size 7 presentation. -/
def goal544 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr67 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons
    .pr89 .pr59 .nil))))))))

/-- Hole 544 of the hub size 7 presentation. -/
def hole544 : Script :=
  (.split .spoke 2 8 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.one 3 2 (.one 6 0 (.two 4
    5 4 .nil))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 2 (.one 6 0 (.two 4 5 2 (.two 1
    2 4 (.two 1 3 5 (.two 2 3 4 .nil))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 2 (.one
    5 0 (.one 6 0 (.two 1 2 4 (.two 3 4 4 .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one
    0 2 (.one 5 1 (.one 6 0 (.two 1 2 4 (.two 3 4 3 .nil)))))) (.split .spoke 1 6 false false
    (.hubcap (.one 0 2 (.one 3 2 (.one 6 0 (.two 1 2 3 (.two 4 5 3 .nil)))))) (.split .spoke 2 6
    false false (.hubcap (.one 0 2 (.one 1 2 (.one 6 0 (.two 2 3 3 (.two 4 5 3 .nil)))))) (.hubcap
    (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 0 (.one 4 2 (.one 5 1 (.one 6 0 .nil))))))))))))))

theorem hole544_ok :
    checkScript theRedpart theDruleFork [] c2holes goal544.1 goal544.2.1 goal544.2.2 hole544 =
      true := by
  decide +kernel

/-- Goal of hole 545 of the hub size 7 presentation. -/
def goal545 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr89 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr69 (.cons .pr69 .pr59 (.cons
    .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 545 of the hub size 7 presentation. -/
def hole545 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 0 (.one 3 0 (.one 4 1 (.two 5 6 5 .nil)))))))

theorem hole545_ok :
    checkScript theRedpart theDruleFork [] c2holes goal545.1 goal545.2.1 goal545.2.2 hole545 =
      true := by
  decide +kernel

/-- Goal of hole 546 of the hub size 7 presentation. -/
def goal546 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr99 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr99 .pr59 (.cons
    .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr69 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 546 of the hub size 7 presentation. -/
def hole546 : Script :=
  (.hubcap (.one 1 2 (.one 2 0 (.one 3 0 (.two 0 4 3 (.two 5 6 5 .nil))))))

theorem hole546_ok :
    checkScript theRedpart theDruleFork [] c2holes goal546.1 goal546.2.1 goal546.2.2 hole546 =
      true := by
  decide +kernel

/-- Goal of hole 547 of the hub size 7 presentation. -/
def goal547 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr68 .pr59 (.cons
    .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr89 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 547 of the hub size 7 presentation. -/
def hole547 : Script :=
  (.hubcap (.one 0 3 (.one 3 0 (.one 4 0 (.one 5 1 (.one 6 2 (.two 1 2 4 .nil)))))))

theorem hole547_ok :
    checkScript theRedpart theDruleFork [] c2holes goal547.1 goal547.2.1 goal547.2.2 hole547 =
      true := by
  decide +kernel

/-- Goal of hole 548 of the hub size 7 presentation. -/
def goal548 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr79 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr68 .pr79 (.cons
    .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 548 of the hub size 7 presentation. -/
def hole548 : Script :=
  (.hubcap (.one 1 2 (.one 2 0 (.one 3 0 (.two 0 4 3 (.two 5 6 5 .nil))))))

theorem hole548_ok :
    checkScript theRedpart theDruleFork [] c2holes goal548.1 goal548.2.1 goal548.2.2 hole548 =
      true := by
  decide +kernel

/-- Goal of hole 549 of the hub size 7 presentation. -/
def goal549 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr69 (.cons .pr68 .pr56 (.cons
    .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr79 .nil))))))))

/-- Hole 549 of the hub size 7 presentation. -/
def hole549 : Script :=
  (.hubcap (.one 3 0 (.two 0 4 3 (.two 1 2 4 (.two 5 6 3 .nil)))))

theorem hole549_ok :
    checkScript theRedpart theDruleFork [] c2holes goal549.1 goal549.2.1 goal549.2.2 hole549 =
      true := by
  decide +kernel

/-- Goal of hole 550 of the hub size 7 presentation. -/
def goal550 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr68 .pr56 (.cons
    .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 550 of the hub size 7 presentation. -/
def hole550 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 2 0 (.one 3 0 (.one 4 1 (.two 0 1 4 (.two 5 6 5
    .nil)))))) (.split .spoke 4 7 false false (.hubcap (.one 2 0 (.one 3 0 (.one 4 0 (.two 0 1 5
    (.two 5 6 5 .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one 2 0 (.one 3 0 (.one 4 0
    (.two 0 1 5 (.two 5 6 5 .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 3
    (.one 2 0 (.one 3 0 (.one 4 1 (.two 5 6 4 .nil))))))) (.hubcap (.one 2 0 (.one 3 0 (.one 5 2
    (.two 0 4 3 (.two 1 6 5 .nil))))))))))

theorem hole550_ok :
    checkScript theRedpart theDruleFork [] c2holes goal550.1 goal550.2.1 goal550.2.2 hole550 =
      true := by
  decide +kernel

/-- Goal of hole 551 of the hub size 7 presentation. -/
def goal551 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr88 .pr56 (.cons
    .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 551 of the hub size 7 presentation. -/
def hole551 : Script :=
  (.hubcap (.one 1 2 (.one 3 0 (.one 4 1 (.two 0 2 2 (.two 5 6 5 .nil))))))

theorem hole551_ok :
    checkScript theRedpart theDruleFork [] c2holes goal551.1 goal551.2.1 goal551.2.2 hole551 =
      true := by
  decide +kernel

/-- Goal of hole 552 of the hub size 7 presentation. -/
def goal552 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr56 (.cons
    .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 552 of the hub size 7 presentation. -/
def hole552 : Script :=
  (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 3 0 (.one 4 1 (.two 1 2 3 (.two 5 6 4
    .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 3 0 (.one 4 0
    (.one 5 2 (.two 2 6 3 .nil))))))) (.split .spoke 4 6 false false (.hubcap (.one 3 0 (.two 0 2 4
    (.two 1 4 1 (.two 5 6 5 .nil))))) (.split .hat 1 6 false false (.hubcap (.one 1 1 (.one 3 0
    (.one 4 0 (.two 0 2 4 (.two 5 6 5 .nil)))))) (.hubcap (.one 0 3 (.one 3 0 (.one 4 0 (.two 1 2 3
    (.two 5 6 4 .nil))))))))))

theorem hole552_ok :
    checkScript theRedpart theDruleFork [] c2holes goal552.1 goal552.2.1 goal552.2.2 hole552 =
      true := by
  decide +kernel

/-- Goal of hole 553 of the hub size 7 presentation. -/
def goal553 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr56 (.cons
    .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 553 of the hub size 7 presentation. -/
def hole553 : Script :=
  (.split .spoke 4 7 false false (.hubcap (.one 3 (-1) (.one 4 0 (.two 5 6 5 (.two 0 1 5 (.two 0 2
    4 (.two 1 2 4 .nil))))))) (.split .spoke 5 6 false false (.hubcap (.one 3 (-1) (.one 4 0 (.two
    5 6 5 (.two 0 1 5 (.two 0 2 4 (.two 1 2 4 .nil))))))) (.split .spoke 6 6 false false (.hubcap
    (.one 0 2 (.one 3 (-1) (.one 4 1 (.two 1 2 4 (.two 5 6 4 .nil)))))) (.split .spoke 4 6 false
    false (.hubcap (.one 3 (-1) (.two 0 4 2 (.two 1 2 4 (.two 5 6 5 .nil))))) (.hubcap (.one 3 (-1)
    (.one 4 0 (.two 5 6 5 (.two 0 1 5 (.two 0 2 4 (.two 1 2 4 .nil)))))))))))

theorem hole553_ok :
    checkScript theRedpart theDruleFork [] c2holes goal553.1 goal553.2.1 goal553.2.2 hole553 =
      true := by
  decide +kernel

/-- Goal of hole 554 of the hub size 7 presentation. -/
def goal554 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr69 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr69 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 554 of the hub size 7 presentation. -/
def hole554 : Script :=
  (.similar 0 6 true)

theorem hole554_ok :
    checkScript theRedpart theDruleFork [] c2holes goal554.1 goal554.2.1 goal554.2.2 hole554 =
      true := by
  decide +kernel

/-- Goal of hole 555 of the hub size 7 presentation. -/
def goal555 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55
    (.cons .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr69 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 555 of the hub size 7 presentation. -/
def hole555 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 4 0 (.two 2 3 2 (.two 5 6 5 .nil))))))

theorem hole555_ok :
    checkScript theRedpart theDruleFork [] c2holes goal555.1 goal555.2.1 goal555.2.2 hole555 =
      true := by
  decide +kernel

/-- Goal of hole 556 of the hub size 7 presentation. -/
def goal556 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55
    (.cons .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr69 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 556 of the hub size 7 presentation. -/
def hole556 : Script :=
  (.hubcap (.one 1 2 (.one 3 0 (.one 4 0 (.two 0 2 3 (.two 5 6 5 .nil))))))

theorem hole556_ok :
    checkScript theRedpart theDruleFork [] c2holes goal556.1 goal556.2.1 goal556.2.2 hole556 =
      true := by
  decide +kernel

/-- Goal of hole 557 of the hub size 7 presentation. -/
def goal557 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr89 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55
    (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr99 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 557 of the hub size 7 presentation. -/
def hole557 : Script :=
  (.hubcap (.one 0 3 (.one 3 1 (.one 4 0 (.one 5 0 (.one 6 2 (.two 1 2 4 .nil)))))))

theorem hole557_ok :
    checkScript theRedpart theDruleFork [] c2holes goal557.1 goal557.2.1 goal557.2.2 hole557 =
      true := by
  decide +kernel

/-- Goal of hole 558 of the hub size 7 presentation. -/
def goal558 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55
    (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr68 .pr69
    (.cons .pr77 .pr59 .nil))))))))

/-- Hole 558 of the hub size 7 presentation. -/
def hole558 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.one 3 1 (.one 4 0 (.one 5 0 (.one 6 4 (.two 1
    2 3 .nil))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 0
    (.one 4 0 (.one 5 0 (.one 6 4 .nil)))))))) (.hubcap (.one 0 2 (.one 3 1 (.one 4 0 (.one 5 0
    (.two 1 2 4 (.two 1 6 6 (.two 2 6 5 .nil))))))))))

theorem hole558_ok :
    checkScript theRedpart theDruleFork [] c2holes goal558.1 goal558.2.1 goal558.2.2 hole558 =
      true := by
  decide +kernel

/-- Goal of hole 559 of the hub size 7 presentation. -/
def goal559 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55
    (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr89 .pr59 (.cons .pr68 .pr69
    (.cons .pr66 .pr59 .nil))))))))

/-- Hole 559 of the hub size 7 presentation. -/
def hole559 : Script :=
  (.split .fan1 6 5 true false .reducible (.split .spoke 5 7 false false (.hubcap (.one 0 3 (.one 1
    2 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 0 (.one 6 2 .nil)))))))) (.split .spoke 1 6 false false
    (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 0 (.one 4 0 (.two
    5 6 5 .nil))))))) (.split .hat 2 5 true false .reducible (.split .spoke 3 6 false false
    (.hubcap (.one 0 3 (.one 1 1 (.one 2 0 (.one 3 1 (.one 4 0 (.two 5 6 5 .nil))))))) (.split
    .spoke 5 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 4 0 (.one 5 2 (.one 6 2 (.two 2 3 2
    .nil))))))) (.hubcap (.one 0 3 (.one 1 1 (.one 4 (-1) (.two 2 3 2 (.two 5 6 5 .nil))))))))))
    (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 0 (.two
    5 6 5 .nil))))))) (.split .hat 2 5 true false .reducible (.split .spoke 3 6 false false
    (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 0 (.two 5 6 5 .nil))))))) (.hubcap
    (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 0 (.two 5 6 5 .nil)))))))))))))

theorem hole559_ok :
    checkScript theRedpart theDruleFork [] c2holes goal559.1 goal559.2.1 goal559.2.2 hole559 =
      true := by
  decide +kernel

/-- Goal of hole 560 of the hub size 7 presentation. -/
def goal560 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr69 .pr69 (.cons .pr89 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr99 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 560 of the hub size 7 presentation. -/
def hole560 : Script :=
  (.hubcap (.one 1 2 (.one 5 0 (.one 6 2 (.two 0 2 3 (.two 3 4 3 .nil))))))

theorem hole560_ok :
    checkScript theRedpart theDruleFork [] c2holes goal560.1 goal560.2.1 goal560.2.2 hole560 =
      true := by
  decide +kernel

/-- Goal of hole 561 of the hub size 7 presentation. -/
def goal561 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr69 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr99 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 561 of the hub size 7 presentation. -/
def hole561 : Script :=
  (.split .spoke 1 6 false false (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 5 0 (.one
    6 2 (.two 1 2 2 (.two 3 4 3 .nil)))))) (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one
    2 0 (.one 4 0 (.one 5 0 (.one 6 2 (.two 1 3 5 .nil))))))) (.split .spoke 1 7 false false
    (.hubcap (.one 0 3 (.one 1 0 (.one 4 2 (.one 5 0 (.one 6 2 (.two 2 3 3 .nil))))))) (.split
    .spoke 6 6 false false (.hubcap (.one 0 2 (.one 5 0 (.one 6 2 (.two 1 2 3 (.two 3 4 3
    .nil)))))) (.hubcap (.one 0 3 (.one 5 (-1) (.one 6 2 (.two 1 2 3 (.two 3 4 3 .nil))))))))))
    (.split .spoke 2 6 true false (.hubcap (.one 5 0 (.two 0 1 5 (.two 2 6 3 (.two 3 4 2 .nil)))))
    (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 4 0 (.one 5 0 (.one 6 2 (.two
    2 3 3 .nil))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 3 0 (.one 5
    0 (.one 6 2 (.two 2 4 3 .nil))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 2
    (.one 5 0 (.two 2 6 3 (.two 3 4 3 .nil)))))) (.hubcap (.one 0 3 (.one 1 2 (.one 5 (-1) (.two 2
    6 3 (.two 3 4 3 .nil)))))))))))

theorem hole561_ok :
    checkScript theRedpart theDruleFork [] c2holes goal561.1 goal561.2.1 goal561.2.2 hole561 =
      true := by
  decide +kernel

/-- Goal of hole 562 of the hub size 7 presentation. -/
def goal562 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr89 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr79 (.cons .pr68 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 562 of the hub size 7 presentation. -/
def hole562 : Script :=
  (.hubcap (.one 1 0 (.two 0 4 3 (.two 2 3 2 (.two 5 6 5 .nil)))))

theorem hole562_ok :
    checkScript theRedpart theDruleFork [] c2holes goal562.1 goal562.2.1 goal562.2.2 hole562 =
      true := by
  decide +kernel

/-- Goal of hole 563 of the hub size 7 presentation. -/
def goal563 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr99 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr67 .pr69 (.cons .pr99 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr79 (.cons .pr68 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 563 of the hub size 7 presentation. -/
def hole563 : Script :=
  (.hubcap (.one 1 2 (.one 2 0 (.one 3 0 (.two 0 4 3 (.two 5 6 5 .nil))))))

theorem hole563_ok :
    checkScript theRedpart theDruleFork [] c2holes goal563.1 goal563.2.1 goal563.2.2 hole563 =
      true := by
  decide +kernel

/-- Goal of hole 564 of the hub size 7 presentation. -/
def goal564 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr77 .pr69 (.cons .pr78 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr79 (.cons .pr68 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 564 of the hub size 7 presentation. -/
def hole564 : Script :=
  (.hubcap (.one 3 0 (.two 0 4 3 (.two 1 2 2 (.two 5 6 5 .nil)))))

theorem hole564_ok :
    checkScript theRedpart theDruleFork [] c2holes goal564.1 goal564.2.1 goal564.2.2 hole564 =
      true := by
  decide +kernel

/-- Goal of hole 565 of the hub size 7 presentation. -/
def goal565 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr77 .pr69 (.cons .pr66 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr79 (.cons .pr68 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 565 of the hub size 7 presentation. -/
def hole565 : Script :=
  (.split .spoke 5 7 false false (.hubcap (.one 0 3 (.one 1 3 (.one 4 0 (.one 5 1 (.one 6 2 (.two 2
    3 1 .nil))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.two 1 6 6 (.two 2 3 1 (.two
    4 5 1 .nil))))) (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 4 0 (.one 5 2 (.two 1 6
    4 (.two 2 3 1 .nil)))))) (.split .spoke 4 6 false false (.hubcap (.one 5 2 (.two 0 4 2 (.two 1
    6 5 (.two 2 3 1 .nil))))) (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 1 (.one 4 0
    (.two 2 3 1 (.two 5 6 5 .nil)))))) (.hubcap (.one 0 2 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0
    (.one 5 1 (.one 6 2 .nil)))))))))))))

theorem hole565_ok :
    checkScript theRedpart theDruleFork [] c2holes goal565.1 goal565.2.1 goal565.2.2 hole565 =
      true := by
  decide +kernel

/-- Goal of hole 566 of the hub size 7 presentation. -/
def goal566 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr66 .pr69 (.cons .pr88 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr79 (.cons .pr68 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 566 of the hub size 7 presentation. -/
def hole566 : Script :=
  (.hubcap (.one 1 2 (.one 3 0 (.one 4 1 (.two 0 2 2 (.two 5 6 5 .nil))))))

theorem hole566_ok :
    checkScript theRedpart theDruleFork [] c2holes goal566.1 goal566.2.1 goal566.2.2 hole566 =
      true := by
  decide +kernel

/-- Goal of hole 567 of the hub size 7 presentation. -/
def goal567 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr56
    .pr59 (.cons .pr59 .pr79 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr66 .pr69 (.cons .pr67 .pr59 (.cons .pr66 .pr69 (.cons .pr67 .pr79 (.cons .pr88 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 567 of the hub size 7 presentation. -/
def hole567 : Script :=
  (.hubcap (.one 0 3 (.one 3 0 (.one 4 0 (.one 5 1 (.one 6 2 (.two 1 2 4 .nil)))))))

theorem hole567_ok :
    checkScript theRedpart theDruleFork [] c2holes goal567.1 goal567.2.1 goal567.2.2 hole567 =
      true := by
  decide +kernel

/-- The goals of the holes of part 16. -/
def part16Holes : List ScriptGoal :=
  [goal531, goal532, goal533, goal534, goal535, goal536, goal537, goal538, goal539, goal540,
    goal541, goal542, goal543, goal544, goal545, goal546, goal547, goal548, goal549, goal550,
    goal551, goal552, goal553, goal554, goal555, goal556, goal557, goal558, goal559, goal560,
    goal561, goal562, goal563, goal564, goal565, goal566, goal567]

theorem part16Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part16Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole531_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole532_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole533_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole534_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole535_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole536_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole537_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole538_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole539_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole540_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole541_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole542_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole543_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole544_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole545_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole546_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole547_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole548_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole549_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole550_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole551_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole552_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole553_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole554_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole555_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole556_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole557_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole558_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole559_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole560_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole561_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole562_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole563_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole564_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole565_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole566_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole567_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
