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
# Presentation for hub size 7, part 13

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 442 of the hub size 7 presentation. -/
def goal442 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr89 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr55 (.cons .pr69 .pr59 (.cons
    .pr67 .pr55 (.cons .pr89 .pr59 (.cons .pr79 .pr69 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 442 of the hub size 7 presentation. -/
def hole442 : Script :=
  (.split .spoke 2 7 false false (.hubcap (.one 0 4 (.one 2 0 (.one 3 0 (.one 4 0 (.one 6 3 (.two 1
    5 3 .nil))))))) (.split .spoke 3 6 true false (.hubcap (.one 4 0 (.two 0 5 4 (.two 1 3 2 (.two
    2 6 4 .nil))))) (.split .spoke 1 6 false false (.hubcap (.one 2 0 (.one 3 1 (.one 4 0 (.two 0 1
    5 (.two 5 6 4 .nil)))))) (.split .fan1 1 5 true false .reducible (.split .spoke 2 6 false false
    (.hubcap (.one 0 4 (.one 1 3 (.one 3 0 (.one 4 0 (.one 5 0 (.two 2 6 3 .nil))))))) (.split
    .fan1 3 5 true false .reducible (.split .spoke 5 7 false false (.hubcap (.one 0 4 (.one 3 0
    (.one 4 0 (.one 5 (-1) (.one 6 3 (.two 1 2 4 .nil))))))) (.split .hat 2 6 false false (.hubcap
    (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3 .nil)))))))) (.split .hat
    2 5 true false (.hubcap (.one 0 3 (.one 1 3 (.one 2 1 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 1
    .nil)))))))) (.split .hat 6 5 false false (.hubcap (.one 0 4 (.one 3 0 (.one 4 0 (.one 5 (-1)
    (.one 6 3 (.two 1 2 4 .nil))))))) (.split .fan2 5 5 true false .reducible (.split .hat 0 5
    false false (.hubcap (.one 0 3 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 2 (.two 1 2 4 .nil)))))))
    (.hubcap (.one 0 4 (.one 1 3 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 0 (.one 6 3
    .nil))))))))))))))))))))

theorem hole442_ok :
    checkScript theRedpart theDruleFork [] c2holes goal442.1 goal442.2.1 goal442.2.2 hole442 =
      true := by
  decide +kernel

/-- Goal of hole 443 of the hub size 7 presentation. -/
def goal443 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr55 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons
    .pr67 .pr55 (.cons .pr89 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 443 of the hub size 7 presentation. -/
def hole443 : Script :=
  (.hubcap (.one 2 0 (.one 3 0 (.one 4 (-1) (.two 0 5 5 (.two 1 6 6 .nil))))))

theorem hole443_ok :
    checkScript theRedpart theDruleFork [] c2holes goal443.1 goal443.2.1 goal443.2.2 hole443 =
      true := by
  decide +kernel

/-- Goal of hole 444 of the hub size 7 presentation. -/
def goal444 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons
    .pr67 .pr55 (.cons .pr89 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 444 of the hub size 7 presentation. -/
def hole444 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 3 0 (.one 4 (-1) (.two 1 2 3 (.two 5 6 5
    .nil)))))) (.split .spoke 3 6 true false (.hubcap (.one 0 3 (.one 4 (-1) (.two 5 6 5 (.two 1 2
    2 (.two 1 3 2 (.two 2 3 3 .nil))))))) (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 2 0
    (.one 3 2 (.one 4 (-1) (.one 5 2 (.two 1 6 4 .nil))))))) (.hubcap (.one 0 3 (.one 2 0 (.one 3 1
    (.one 4 (-1) (.one 5 2 (.two 1 6 5 .nil))))))))))

theorem hole444_ok :
    checkScript theRedpart theDruleFork [] c2holes goal444.1 goal444.2.1 goal444.2.2 hole444 =
      true := by
  decide +kernel

/-- Goal of hole 445 of the hub size 7 presentation. -/
def goal445 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons
    .pr67 .pr55 (.cons .pr89 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 445 of the hub size 7 presentation. -/
def hole445 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 3 0 (.one 4 (-1) (.two 0 2 4 (.two 1 5 4 (.two 1 6
    6 (.two 5 6 5 .nil))))))) (.split .spoke 3 6 true false (.hubcap (.one 3 1 (.one 4 (-1) (.two 5
    6 5 (.two 0 1 4 (.two 0 2 4 (.two 1 2 3 .nil))))))) (.split .fan1 3 5 true false .reducible
    (.split .hat 1 5 false false (.hubcap (.one 3 0 (.one 4 (-1) (.two 5 6 5 (.two 0 1 5 (.two 0 2
    4 (.two 1 2 4 .nil))))))) (.hubcap (.one 0 4 (.one 3 0 (.one 4 (-1) (.one 5 0 (.one 6 3 (.two 1
    2 4 .nil)))))))))))

theorem hole445_ok :
    checkScript theRedpart theDruleFork [] c2holes goal445.1 goal445.2.1 goal445.2.2 hole445 =
      true := by
  decide +kernel

/-- Goal of hole 446 of the hub size 7 presentation. -/
def goal446 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons
    .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 446 of the hub size 7 presentation. -/
def hole446 : Script :=
  (.split .spoke 6 6 false true (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2
    0 (.one 3 2 (.one 4 2 (.one 5 0 (.one 6 2 .nil)))))))) (.hubcap (.one 0 3 (.one 1 3 (.one 2
    (-1) (.one 5 0 (.one 6 2 (.two 3 4 3 .nil)))))))) (.split .spoke 1 6 false false (.split .hat 5
    5 true false (.similar 0 6 true) (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 2
    (.one 2 0 (.one 3 2 (.one 4 0 (.one 5 0 (.one 6 3 .nil)))))))) (.split .spoke 4 6 false false
    (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 2 (.one 5 0 (.one 6 3 .nil))))))))
    (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 5 (-1) (.one 6 3 (.two 3 4 3 .nil))))))))))
    (.split .spoke 3 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 (-1) (.one 3 2 (.one 4 0
    (.two 5 6 2 .nil))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2
    (-1) (.one 3 0 (.one 4 2 (.two 5 6 2 .nil))))))) (.split .hat 1 5 false false (.hubcap (.one 0
    3 (.one 1 2 (.one 2 (-1) (.one 3 2 (.one 4 2 (.one 5 (-1) (.one 6 2 .nil)))))))) (.split .fan1
    1 5 true false .reducible (.split .hat 4 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2
    (-1) (.one 5 (-1) (.one 6 3 (.two 3 4 2 .nil))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 (-1)
    (.one 3 2 (.one 4 1 (.one 5 (-1) (.one 6 2 .nil)))))))))))))))

theorem hole446_ok :
    checkScript theRedpart theDruleFork [] c2holes goal446.1 goal446.2.1 goal446.2.2 hole446 =
      true := by
  decide +kernel

/-- Goal of hole 447 of the hub size 7 presentation. -/
def goal447 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons
    .pr77 .pr55 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 447 of the hub size 7 presentation. -/
def hole447 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.one 4 0 (.one 5 0 (.one 6 2 (.two 1 3 5 .nil)))))))

theorem hole447_ok :
    checkScript theRedpart theDruleFork [] c2holes goal447.1 goal447.2.1 goal447.2.2 hole447 =
      true := by
  decide +kernel

/-- Goal of hole 448 of the hub size 7 presentation. -/
def goal448 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons
    .pr77 .pr55 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 448 of the hub size 7 presentation. -/
def hole448 : Script :=
  (.split .spoke 2 6 true false (.hubcap (.one 0 3 (.one 4 0 (.one 5 0 (.two 1 3 4 (.two 2 6 3
    .nil)))))) (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 1 (.one 3 0
    (.one 4 0 (.one 5 0 (.one 6 2 .nil)))))))) (.split .hat 1 5 false false (.hubcap (.one 0 2
    (.one 1 2 (.one 2 1 (.one 3 2 (.one 4 0 (.one 5 0 (.one 6 2 .nil)))))))) (.hubcap (.one 0 3
    (.one 1 3 (.one 3 2 (.one 4 0 (.one 5 0 (.two 2 6 2 .nil))))))))))

theorem hole448_ok :
    checkScript theRedpart theDruleFork [] c2holes goal448.1 goal448.2.1 goal448.2.2 hole448 =
      true := by
  decide +kernel

/-- Goal of hole 449 of the hub size 7 presentation. -/
def goal449 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons
    .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 449 of the hub size 7 presentation. -/
def hole449 : Script :=
  (.split .spoke 1 6 false false (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one
    2 2 (.one 5 0 (.one 6 2 (.two 3 4 3 .nil))))))) (.hubcap (.one 0 2 (.one 5 0 (.one 6 2 (.two 1
    2 2 (.two 3 4 4 .nil))))))) (.split .hat 2 5 true false .reducible (.split .spoke 2 6 false
    false (.hubcap (.one 1 2 (.one 2 1 (.one 5 0 (.two 0 6 4 (.two 3 4 3 .nil)))))) (.hubcap (.one
    0 2 (.one 1 2 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 0 (.one 6 2 .nil)))))))))))

theorem hole449_ok :
    checkScript theRedpart theDruleFork [] c2holes goal449.1 goal449.2.1 goal449.2.2 hole449 =
      true := by
  decide +kernel

/-- Goal of hole 450 of the hub size 7 presentation. -/
def goal450 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr89 .pr59
    (.cons6 .pr59 .pr55 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons6 .pr59 .pr55 .nil))))))))

/-- Hole 450 of the hub size 7 presentation. -/
def hole450 : Script :=
  (.split .hat 0 6 true false .reducible (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.one 5
    (-1) (.one 6 1 (.two 1 2 3 (.two 3 4 4 .nil)))))) (.hubcap (.one 0 3 (.one 5 (-1) (.one 6 1
    (.two 1 2 4 (.two 3 4 3 .nil))))))))

theorem hole450_ok :
    checkScript theRedpart theDruleFork [] c2holes goal450.1 goal450.2.1 goal450.2.2 hole450 =
      true := by
  decide +kernel

/-- Goal of hole 451 of the hub size 7 presentation. -/
def goal451 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons
    .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 451 of the hub size 7 presentation. -/
def hole451 : Script :=
  (.split .spoke 2 6 true false (.hubcap (.one 1 3 (.one 4 0 (.one 6 2 (.two 0 5 2 (.two 2 3 3
    .nil)))))) (.split .spoke 4 6 false false (.hubcap (.one 3 0 (.two 0 5 3 (.two 1 4 3 (.two 2 6
    4 .nil))))) (.split .spoke 1 6 true false (.hubcap (.one 0 4 (.one 1 3 (.one 3 1 (.one 4 0
    (.one 5 (-1) (.two 2 6 3 .nil))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1
    3 (.one 2 0 (.one 3 2 (.one 4 0 (.one 5 (-1) (.one 6 3 .nil)))))))) (.hubcap (.one 0 3 (.one 1
    1 (.one 5 (-1) (.two 2 6 4 (.two 3 4 3 .nil))))))))))

theorem hole451_ok :
    checkScript theRedpart theDruleFork [] c2holes goal451.1 goal451.2.1 goal451.2.2 hole451 =
      true := by
  decide +kernel

/-- Goal of hole 452 of the hub size 7 presentation. -/
def goal452 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr79 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons
    .pr67 .pr55 (.cons .pr67 .pr79 (.cons .pr89 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 452 of the hub size 7 presentation. -/
def hole452 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 4 0 (.one 5 0 (.two 1 2 3 (.two 3 6 4
    .nil)))))) (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 1 (.one 3 0
    (.one 4 0 (.two 5 6 2 .nil))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 4 (.one 3 0
    (.one 4 0 (.two 1 2 4 (.two 5 6 2 .nil)))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 1
    (.one 4 0 (.one 5 0 (.one 6 2 .nil)))))))))))

theorem hole452_ok :
    checkScript theRedpart theDruleFork [] c2holes goal452.1 goal452.2.1 goal452.2.2 hole452 =
      true := by
  decide +kernel

/-- Goal of hole 453 of the hub size 7 presentation. -/
def goal453 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr79
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr79 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons
    .pr67 .pr55 (.cons .pr67 .pr56 (.cons .pr89 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 453 of the hub size 7 presentation. -/
def hole453 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.one 5 0 (.one 6 1 (.two 1 2 3 (.two 3 4 4
    .nil)))))) (.hubcap (.one 6 1 (.two 0 5 2 (.two 1 2 4 (.two 3 4 3 .nil))))))

theorem hole453_ok :
    checkScript theRedpart theDruleFork [] c2holes goal453.1 goal453.2.1 goal453.2.2 hole453 =
      true := by
  decide +kernel

/-- Goal of hole 454 of the hub size 7 presentation. -/
def goal454 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr56 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons
    .pr77 .pr55 (.cons .pr67 .pr56 (.cons .pr89 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 454 of the hub size 7 presentation. -/
def hole454 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 2 0 (.one 4 0 (.one 5 0 (.two 0 1 5 (.two 3 6 5
    .nil)))))) (.split .spoke 2 6 true false (.hubcap (.one 4 0 (.two 0 3 4 (.two 1 2 4 (.two 5 6 2
    .nil))))) (.split .spoke 4 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 1 (.one 3 0 (.one
    4 0 (.two 5 6 2 .nil))))))) (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1
    (.one 3 2 (.one 4 0 (.one 5 (-1) (.one 6 2 .nil)))))))) (.split .fan1 1 5 true false .reducible
    (.split .hat 2 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 (-1) (.one 3 2 (.one 4 0
    (.one 5 (-1) (.one 6 3 .nil)))))))) (.split .hat 4 5 false false (.hubcap (.one 0 4 (.one 1 3
    (.one 3 1 (.one 4 0 (.one 5 (-1) (.two 2 6 3 .nil))))))) (.split .hat 0 5 false false (.hubcap
    (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 2 (.one 4 0 (.one 5 (-1) (.one 6 2 .nil)))))))) (.hubcap
    (.one 0 4 (.one 1 3 (.one 2 (-1) (.one 3 2 (.one 4 0 (.one 5 (-1) (.one 6 3
    .nil))))))))))))))))

theorem hole454_ok :
    checkScript theRedpart theDruleFork [] c2holes goal454.1 goal454.2.1 goal454.2.2 hole454 =
      true := by
  decide +kernel

/-- Goal of hole 455 of the hub size 7 presentation. -/
def goal455 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr56 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons
    .pr66 .pr55 (.cons .pr67 .pr56 (.cons .pr89 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 455 of the hub size 7 presentation. -/
def hole455 : Script :=
  (.split .spoke 2 6 true false (.split .spoke 1 6 true false (.hubcap (.one 0 3 (.one 1 2 (.one 3
    1 (.one 4 1 (.one 5 0 (.two 2 6 3 .nil))))))) (.split .spoke 4 6 false false (.hubcap (.one 5 0
    (.two 0 4 4 (.two 1 2 2 (.two 3 6 4 .nil))))) (.split .hat 1 5 false false (.hubcap (.one 0 3
    (.one 1 0 (.one 2 2 (.one 3 3 (.one 5 (-1) (.two 4 6 3 .nil))))))) (.hubcap (.one 0 3 (.one 1 1
    (.one 2 1 (.one 5 (-1) (.one 6 3 (.two 3 4 3 .nil)))))))))) (.split .spoke 1 6 false false
    (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 3 0 (.one 4 2 (.one 5 0 (.two
    2 6 4 .nil))))))) (.hubcap (.one 0 3 (.one 1 1 (.one 5 (-1) (.two 2 6 4 (.two 3 4 3 .nil)))))))
    (.split .fan2 2 5 true false .reducible (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one
    1 2 (.one 2 1 (.one 3 0 (.one 4 2 (.one 5 0 (.one 6 2 .nil)))))))) (.hubcap (.one 0 3 (.one 1 2
    (.one 2 1 (.one 5 (-1) (.one 6 2 (.two 3 4 3 .nil)))))))))))

theorem hole455_ok :
    checkScript theRedpart theDruleFork [] c2holes goal455.1 goal455.2.1 goal455.2.2 hole455 =
      true := by
  decide +kernel

/-- Goal of hole 456 of the hub size 7 presentation. -/
def goal456 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59
    .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr55
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 456 of the hub size 7 presentation. -/
def hole456 : Script :=
  (.similar 0 6 true)

theorem hole456_ok :
    checkScript theRedpart theDruleFork [] c2holes goal456.1 goal456.2.1 goal456.2.2 hole456 =
      true := by
  decide +kernel

/-- Goal of hole 457 of the hub size 7 presentation. -/
def goal457 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59
    .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr67 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 457 of the hub size 7 presentation. -/
def hole457 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 2 (.one 2 0 (.one 3 0 (.two 1 6 4 (.two 4 5 4
    .nil)))))) (.hubcap (.one 0 3 (.one 2 (-1) (.one 3 0 (.two 1 6 4 (.two 4 5 4 .nil)))))))

theorem hole457_ok :
    checkScript theRedpart theDruleFork [] c2holes goal457.1 goal457.2.1 goal457.2.2 hole457 =
      true := by
  decide +kernel

/-- Goal of hole 458 of the hub size 7 presentation. -/
def goal458 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59
    .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr67 .pr55 (.cons .pr66 .pr59 (.cons .pr67 .pr69
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 458 of the hub size 7 presentation. -/
def hole458 : Script :=
  (.split .spoke 1 6 false false (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one
    2 0 (.two 3 4 3 (.two 5 6 3 .nil)))))) (.split .spoke 3 6 false false (.hubcap (.one 0 2 (.one
    1 2 (.one 2 0 (.one 3 2 (.one 4 0 (.two 5 6 4 .nil))))))) (.split .spoke 5 6 false false
    (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.two 3 4 3 (.two 5 6 3 .nil)))))) (.hubcap (.one 0 2
    (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 0 (.one 5 2 (.one 6 3 .nil))))))))))) (.split .spoke 6 6
    false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 (-1) (.two 3 4 3 (.two 5 6 3 .nil))))))
    (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 (-1) (.one 3 2 (.one 4 0
    (.two 5 6 4 .nil))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2
    (-1) (.two 3 4 3 (.two 5 6 3 .nil)))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 (-1) (.one 3 0
    (.one 4 0 (.one 5 2 (.one 6 3 .nil))))))))))))

theorem hole458_ok :
    checkScript theRedpart theDruleFork [] c2holes goal458.1 goal458.2.1 goal458.2.2 hole458 =
      true := by
  decide +kernel

/-- Goal of hole 459 of the hub size 7 presentation. -/
def goal459 : ScriptGoal :=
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
    .pr55 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 459 of the hub size 7 presentation. -/
def hole459 : Script :=
  (.hubcap (.one 0 2 (.one 3 0 (.two 1 2 3 (.two 4 5 3 (.two 4 6 4 (.two 5 6 4 .nil)))))))

theorem hole459_ok :
    checkScript theRedpart theDruleFork [] c2holes goal459.1 goal459.2.1 goal459.2.2 hole459 =
      true := by
  decide +kernel

/-- Goal of hole 460 of the hub size 7 presentation. -/
def goal460 : ScriptGoal :=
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
    .pr55 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 460 of the hub size 7 presentation. -/
def hole460 : Script :=
  (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 2 0 (.one 4 0 (.two 1 3 4 (.two 5 6 4
    .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 2 0 (.two 1 3 4 (.two 4 5 3
    (.two 4 6 3 (.two 5 6 3 .nil))))))) (.split .spoke 4 6 true false .reducible (.hubcap (.one 0 2
    (.one 2 0 (.one 4 0 (.two 1 3 4 (.two 5 6 4 .nil)))))))))

theorem hole460_ok :
    checkScript theRedpart theDruleFork [] c2holes goal460.1 goal460.2.1 goal460.2.2 hole460 =
      true := by
  decide +kernel

/-- Goal of hole 461 of the hub size 7 presentation. -/
def goal461 : ScriptGoal :=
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
    .pr55 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 461 of the hub size 7 presentation. -/
def hole461 : Script :=
  (.split .hat 2 5 true false .reducible (.split .spoke 4 6 true false (.hubcap (.one 0 2 (.one 1 1
    (.one 6 2 (.two 2 3 3 (.two 4 5 2 .nil)))))) (.split .spoke 5 6 false false (.hubcap (.one 0 2
    (.one 1 1 (.one 4 0 (.two 2 3 3 (.two 5 6 4 .nil)))))) (.split .spoke 6 6 false false (.hubcap
    (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 2 (.one 5 0 (.two 4 6 3 .nil))))))) (.hubcap (.one 0 2
    (.one 1 1 (.one 2 2 (.two 3 4 1 (.two 5 6 4 .nil))))))))))

theorem hole461_ok :
    checkScript theRedpart theDruleFork [] c2holes goal461.1 goal461.2.1 goal461.2.2 hole461 =
      true := by
  decide +kernel

/-- Goal of hole 462 of the hub size 7 presentation. -/
def goal462 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr55 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr66 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 462 of the hub size 7 presentation. -/
def hole462 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.one 3 0 (.one 4 2 (.two 5
    6 4 .nil))))))) (.split .spoke 3 6 false true (.split .fan1 3 5 true false .reducible (.split
    .spoke 5 6 false false (.hubcap (.one 0 2 (.one 3 0 (.one 4 0 (.two 1 2 4 (.two 5 6 4
    .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 3 0 (.one 5 1 (.two 1 2 4
    (.two 4 6 3 .nil)))))) (.split .spoke 4 6 true false .reducible (.hubcap (.one 0 2 (.one 3 0
    (.one 4 0 (.two 1 2 4 (.two 5 6 4 .nil)))))))))) (.split .hat 2 5 true false .reducible (.split
    .fan1 2 5 true false .reducible (.split .fan1 3 5 true false .reducible (.split .spoke 4 6 true
    false (.hubcap (.one 0 2 (.one 3 1 (.one 4 1 (.two 1 2 3 (.two 5 6 3 .nil)))))) (.split .hat 5
    5 true false (.similar 0 6 true) (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 3 1
    (.one 4 0 (.two 1 2 3 (.two 5 6 4 .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2
    (.one 1 2 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 0 (.one 6 2 .nil)))))))) (.hubcap (.one 0 2
    (.one 3 1 (.one 4 0 (.two 1 2 3 (.two 5 6 4 .nil)))))))))))))))

theorem hole462_ok :
    checkScript theRedpart theDruleFork [] c2holes goal462.1 goal462.2.1 goal462.2.2 hole462 =
      true := by
  decide +kernel

/-- Goal of hole 463 of the hub size 7 presentation. -/
def goal463 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons6 .pr55 .pr55 (.cons .pr67 .pr59 (.cons
    .pr67 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr67 .pr59 .nil))))))), (.cons .pr55
    .pr69 (.cons6 .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr79 (.cons .pr67
    .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 463 of the hub size 7 presentation. -/
def hole463 : Script :=
  .reducible

theorem hole463_ok :
    checkScript theRedpart theDruleFork [] c2holes goal463.1 goal463.2.1 goal463.2.2 hole463 =
      true := by
  decide +kernel

/-- Goal of hole 464 of the hub size 7 presentation. -/
def goal464 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59
    .pr55 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons6 .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 464 of the hub size 7 presentation. -/
def hole464 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 0 (.two 4 5 3 (.two 4 6 3 (.two 5 6 3 .nil))))))))

theorem hole464_ok :
    checkScript theRedpart theDruleFork [] c2holes goal464.1 goal464.2.1 goal464.2.2 hole464 =
      true := by
  decide +kernel

/-- Goal of hole 465 of the hub size 7 presentation. -/
def goal465 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr55 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons6 .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 465 of the hub size 7 presentation. -/
def hole465 : Script :=
  (.split .spoke 3 6 true false .reducible (.split .fan1 3 5 true false .reducible (.split .spoke 4
    6 true false (.hubcap (.one 0 3 (.one 3 0 (.two 1 2 4 (.two 4 5 2 (.two 4 6 2 (.two 5 6 3
    .nil))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 3 0 (.one 4 0 (.one 5 1
    (.one 6 2 (.two 1 2 4 .nil))))))) (.hubcap (.one 0 3 (.one 3 0 (.one 5 0 (.two 1 2 4 (.two 4 6
    3 .nil))))))))))

theorem hole465_ok :
    checkScript theRedpart theDruleFork [] c2holes goal465.1 goal465.2.1 goal465.2.2 hole465 =
      true := by
  decide +kernel

/-- Goal of hole 466 of the hub size 7 presentation. -/
def goal466 : ScriptGoal :=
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
    .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr55 (.cons .pr77 .pr56 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 .nil))))))))

/-- Hole 466 of the hub size 7 presentation. -/
def hole466 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 0 (.one 3 0 (.two 4 5 3 (.two
    4 6 4 (.two 5 6 4 .nil)))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 2 0
    (.one 4 0 (.two 1 3 4 (.two 5 6 4 .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2
    (.one 1 3 (.one 2 0 (.one 3 2 (.one 5 0 (.two 4 6 3 .nil))))))) (.hubcap (.one 0 2 (.one 2 0
    (.one 4 0 (.two 1 3 4 (.two 5 6 4 .nil)))))))))

theorem hole466_ok :
    checkScript theRedpart theDruleFork [] c2holes goal466.1 goal466.2.1 goal466.2.2 hole466 =
      true := by
  decide +kernel

/-- Goal of hole 467 of the hub size 7 presentation. -/
def goal467 : ScriptGoal :=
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
    .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr59
    (.cons .pr77 .pr55 .nil))))))))

/-- Hole 467 of the hub size 7 presentation. -/
def hole467 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.one 4 0 (.two 1 3 5 (.two 5 6 3 .nil))))))

theorem hole467_ok :
    checkScript theRedpart theDruleFork [] c2holes goal467.1 goal467.2.1 goal467.2.2 hole467 =
      true := by
  decide +kernel

/-- Goal of hole 468 of the hub size 7 presentation. -/
def goal468 : ScriptGoal :=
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
    .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 .nil))))))), (.cons .pr55 .pr69
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr59
    (.cons .pr66 .pr55 .nil))))))))

/-- Hole 468 of the hub size 7 presentation. -/
def hole468 : Script :=
  (.split .hat 5 5 true false .reducible (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 1
    3 (.one 2 0 (.one 3 1 (.one 4 0 (.two 5 6 4 .nil))))))) (.split .spoke 5 6 true false
    .reducible (.hubcap (.one 0 2 (.one 2 0 (.one 4 0 (.two 1 3 5 (.two 5 6 3 .nil)))))))))

theorem hole468_ok :
    checkScript theRedpart theDruleFork [] c2holes goal468.1 goal468.2.1 goal468.2.2 hole468 =
      true := by
  decide +kernel

/-- The goals of the holes of part 13. -/
def part13Holes : List ScriptGoal :=
  [goal442, goal443, goal444, goal445, goal446, goal447, goal448, goal449, goal450, goal451,
    goal452, goal453, goal454, goal455, goal456, goal457, goal458, goal459, goal460, goal461,
    goal462, goal463, goal464, goal465, goal466, goal467, goal468]

theorem part13Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part13Holes, g.Holds := by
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
