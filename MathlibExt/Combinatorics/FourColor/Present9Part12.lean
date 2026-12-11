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
# Presentation for hub size 9, part 12

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): subtrees of the presentation script for hub size 9, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Goal of hole 441 of the hub size 9 presentation. -/
def goal441 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 441 of the hub size 9 presentation. -/
def hole441 : Script :=
  (.split .spoke 4 6 true false (.similar 0 4 true) (.split .spoke 2 6 false false (.hubcap (.one 0
    4 (.one 1 2 (.one 2 4 (.one 3 2 (.one 4 4 (.one 5 3 (.one 6 4 (.one 7 4 (.one 8 3
    .nil)))))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 5 (.one 3 3
    (.one 4 4 (.one 5 2 (.one 8 3 (.two 6 7 6 .nil))))))))) (.split .spoke 7 6 false false (.hubcap
    (.one 0 4 (.one 1 3 (.one 2 5 (.one 3 3 (.one 4 4 (.one 5 3 (.one 8 2 (.two 6 7 6 .nil)))))))))
    (.split .spoke 0 7 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 5 (.one 3 3 (.one 4 3 (.one
    5 3 (.one 6 4 (.one 7 4 (.one 8 3 .nil)))))))))) (.hubcap (.one 0 3 (.one 1 3 (.one 2 5 (.one 3
    3 (.one 4 3 (.one 5 3 (.one 8 3 (.two 6 7 7 .nil))))))))))))))

theorem hole441_ok :
    checkScript theRedpart theDruleFork [] c2holes goal441.1 goal441.2.1 goal441.2.2 hole441 =
      true := by
  decide +kernel

/-- Goal of hole 442 of the hub size 9 presentation. -/
def goal442 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 442 of the hub size 9 presentation. -/
def hole442 : Script :=
  (.similar 0 4 true)

theorem hole442_ok :
    checkScript theRedpart theDruleFork [] c2holes goal442.1 goal442.2.1 goal442.2.2 hole442 =
      true := by
  decide +kernel

/-- Goal of hole 443 of the hub size 9 presentation. -/
def goal443 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 443 of the hub size 9 presentation. -/
def hole443 : Script :=
  (.hubcap (.one 0 4 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 3 (.two 1 2 4 (.two 3 4 7 .nil))))))))

theorem hole443_ok :
    checkScript theRedpart theDruleFork [] c2holes goal443.1 goal443.2.1 goal443.2.2 hole443 =
      true := by
  decide +kernel

/-- Goal of hole 444 of the hub size 9 presentation. -/
def goal444 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 444 of the hub size 9 presentation. -/
def hole444 : Script :=
  (.hubcap (.one 2 2 (.one 6 4 (.one 7 4 (.two 0 1 6 (.two 3 4 7 (.two 5 8 7 .nil)))))))

theorem hole444_ok :
    checkScript theRedpart theDruleFork [] c2holes goal444.1 goal444.2.1 goal444.2.2 hole444 =
      true := by
  decide +kernel

/-- Goal of hole 445 of the hub size 9 presentation. -/
def goal445 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 445 of the hub size 9 presentation. -/
def hole445 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 4 (.one 6 4 (.one 7 4 (.two 3 4 5 (.two 5 8 7 .nil))))))))

theorem hole445_ok :
    checkScript theRedpart theDruleFork [] c2holes goal445.1 goal445.2.1 goal445.2.2 hole445 =
      true := by
  decide +kernel

/-- Goal of hole 446 of the hub size 9 presentation. -/
def goal446 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 446 of the hub size 9 presentation. -/
def hole446 : Script :=
  (.hubcap (.one 0 4 (.one 6 4 (.one 7 4 (.two 1 2 5 (.two 3 4 6 (.two 5 8 7 .nil)))))))

theorem hole446_ok :
    checkScript theRedpart theDruleFork [] c2holes goal446.1 goal446.2.1 goal446.2.2 hole446 =
      true := by
  decide +kernel

/-- Goal of hole 447 of the hub size 9 presentation. -/
def goal447 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 447 of the hub size 9 presentation. -/
def hole447 : Script :=
  (.hubcap (.one 0 4 (.one 5 3 (.one 6 4 (.one 7 4 (.one 8 4 (.two 1 2 6 (.two 3 4 5 .nil))))))))

theorem hole447_ok :
    checkScript theRedpart theDruleFork [] c2holes goal447.1 goal447.2.1 goal447.2.2 hole447 =
      true := by
  decide +kernel

/-- Goal of hole 448 of the hub size 9 presentation. -/
def goal448 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 448 of the hub size 9 presentation. -/
def hole448 : Script :=
  (.hubcap (.one 0 4 (.one 5 3 (.one 8 4 (.two 1 2 6 (.two 3 4 7 (.two 6 7 6 .nil)))))))

theorem hole448_ok :
    checkScript theRedpart theDruleFork [] c2holes goal448.1 goal448.2.1 goal448.2.2 hole448 =
      true := by
  decide +kernel

/-- Goal of hole 449 of the hub size 9 presentation. -/
def goal449 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 449 of the hub size 9 presentation. -/
def hole449 : Script :=
  (.split .spoke 7 6 false false (.hubcap (.one 0 4 (.one 5 4 (.one 8 3 (.two 1 2 6 (.two 3 4 7
    (.two 6 7 6 .nil))))))) (.hubcap (.two 2 3 6 (.two 5 8 7 (.two 6 7 7 (.two 0 1 7 (.two 0 4 7
    (.two 1 4 7 .nil))))))))

theorem hole449_ok :
    checkScript theRedpart theDruleFork [] c2holes goal449.1 goal449.2.1 goal449.2.2 hole449 =
      true := by
  decide +kernel

/-- Goal of hole 450 of the hub size 9 presentation. -/
def goal450 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 450 of the hub size 9 presentation. -/
def hole450 : Script :=
  (.similar 0 3 false)

theorem hole450_ok :
    checkScript theRedpart theDruleFork [] c2holes goal450.1 goal450.2.1 goal450.2.2 hole450 =
      true := by
  decide +kernel

/-- Goal of hole 451 of the hub size 9 presentation. -/
def goal451 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 451 of the hub size 9 presentation. -/
def hole451 : Script :=
  (.similar 0 7 false)

theorem hole451_ok :
    checkScript theRedpart theDruleFork [] c2holes goal451.1 goal451.2.1 goal451.2.2 hole451 =
      true := by
  decide +kernel

/-- Goal of hole 452 of the hub size 9 presentation. -/
def goal452 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 452 of the hub size 9 presentation. -/
def hole452 : Script :=
  (.similar 0 5 false)

theorem hole452_ok :
    checkScript theRedpart theDruleFork [] c2holes goal452.1 goal452.2.1 goal452.2.2 hole452 =
      true := by
  decide +kernel

/-- Goal of hole 453 of the hub size 9 presentation. -/
def goal453 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 453 of the hub size 9 presentation. -/
def hole453 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 2 4 (.one 3 4 (.one 5 5 (.one 7 5 (.one 8 3 (.two 4 6 7
    .nil)))))))))

theorem hole453_ok :
    checkScript theRedpart theDruleFork [] c2holes goal453.1 goal453.2.1 goal453.2.2 hole453 =
      true := by
  decide +kernel

/-- Goal of hole 454 of the hub size 9 presentation. -/
def goal454 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 454 of the hub size 9 presentation. -/
def hole454 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 3 4 (.one 4 4 (.one 5 5 (.one 7 5 (.two 6 8 7
    .nil)))))))))

theorem hole454_ok :
    checkScript theRedpart theDruleFork [] c2holes goal454.1 goal454.2.1 goal454.2.2 hole454 =
      true := by
  decide +kernel

/-- Goal of hole 455 of the hub size 9 presentation. -/
def goal455 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 455 of the hub size 9 presentation. -/
def hole455 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 3 (.one 4 4 (.one 5 5 (.one 7 5 (.two 6 8 7
    .nil)))))))))

theorem hole455_ok :
    checkScript theRedpart theDruleFork [] c2holes goal455.1 goal455.2.1 goal455.2.2 hole455 =
      true := by
  decide +kernel

/-- Goal of hole 456 of the hub size 9 presentation. -/
def goal456 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 456 of the hub size 9 presentation. -/
def hole456 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 2 (.one 3 0 (.one 4 3 (.one 5 5 (.one 7 5 (.two 6 8 7
    .nil)))))))))

theorem hole456_ok :
    checkScript theRedpart theDruleFork [] c2holes goal456.1 goal456.2.1 goal456.2.2 hole456 =
      true := by
  decide +kernel

/-- Goal of hole 457 of the hub size 9 presentation. -/
def goal457 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 457 of the hub size 9 presentation. -/
def hole457 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 5 (.one 8 4 (.two 2 3 7
    .nil)))))))))

theorem hole457_ok :
    checkScript theRedpart theDruleFork [] c2holes goal457.1 goal457.2.1 goal457.2.2 hole457 =
      true := by
  decide +kernel

/-- Goal of hole 458 of the hub size 9 presentation. -/
def goal458 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 458 of the hub size 9 presentation. -/
def hole458 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 4 4 (.one 5 5 (.one 6 3 (.one 7 0 (.one 8 3 (.two 2 3 7
    .nil)))))))))

theorem hole458_ok :
    checkScript theRedpart theDruleFork [] c2holes goal458.1 goal458.2.1 goal458.2.2 hole458 =
      true := by
  decide +kernel

/-- Goal of hole 459 of the hub size 9 presentation. -/
def goal459 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 459 of the hub size 9 presentation. -/
def hole459 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 5 5 (.one 7 5 (.one 8 3 (.two 2
    3 5 (.two 4 6 7 .nil)))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 1 0 (.one
    5 5 (.one 7 5 (.one 8 3 (.two 2 3 6 (.two 4 6 7 .nil)))))))) (.split .spoke 3 6 false false
    (.hubcap (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 3 (.two 0 1 5 (.two 2 3 5 .nil))))))))
    (.split .spoke 5 6 false false (.hubcap (.one 4 3 (.one 5 4 (.one 6 3 (.one 7 5 (.one 8 3 (.two
    0 1 5 (.two 2 3 7 .nil)))))))) (.split .spoke 7 6 false false (.hubcap (.one 4 4 (.one 5 5
    (.one 6 3 (.one 7 4 (.one 8 2 (.two 0 1 5 (.two 2 3 7 .nil)))))))) (.split .hat 4 5 true false
    .reducible (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 3 3 (.one 4 3 (.one 5 5 (.one
    6 4 (.one 7 5 (.one 8 3 (.two 1 2 4 .nil))))))))) (.split .hat 2 5 false false (.hubcap (.one 0
    4 (.one 3 3 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 3 (.two 1 2 3 .nil)))))))))
    (.hubcap (.one 0 3 (.one 1 2 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 3 (.two 2 3 5
    .nil)))))))))))))))))

theorem hole459_ok :
    checkScript theRedpart theDruleFork [] c2holes goal459.1 goal459.2.1 goal459.2.2 hole459 =
      true := by
  decide +kernel

/-- Goal of hole 460 of the hub size 9 presentation. -/
def goal460 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 460 of the hub size 9 presentation. -/
def hole460 : Script :=
  (.similar 0 5 true)

theorem hole460_ok :
    checkScript theRedpart theDruleFork [] c2holes goal460.1 goal460.2.1 goal460.2.2 hole460 =
      true := by
  decide +kernel

/-- Goal of hole 461 of the hub size 9 presentation. -/
def goal461 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr79 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 461 of the hub size 9 presentation. -/
def hole461 : Script :=
  (.hubcap (.one 2 2 (.two 0 1 5 (.two 3 6 7 (.two 4 7 8 (.two 5 8 8 .nil))))))

theorem hole461_ok :
    checkScript theRedpart theDruleFork [] c2holes goal461.1 goal461.2.1 goal461.2.2 hole461 =
      true := by
  decide +kernel

/-- Goal of hole 462 of the hub size 9 presentation. -/
def goal462 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 462 of the hub size 9 presentation. -/
def hole462 : Script :=
  (.split .hat 0 6 true false .reducible (.split .spoke 1 6 false false (.hubcap (.one 0 1 (.one 1
    3 (.one 2 2 (.one 3 4 (.one 5 5 (.one 7 5 (.one 8 3 (.two 4 6 7 .nil))))))))) (.split .spoke 2
    6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 4 (.one 5 5 (.one 8 3 (.two 3 6 6 (.two 4 7
    8 .nil)))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 3 (.one 4 3 (.one 5 4
    (.one 6 3 (.one 7 5 (.one 8 3 (.two 2 3 7 .nil))))))))) (.split .spoke 7 6 false false (.hubcap
    (.one 0 2 (.one 1 3 (.one 4 4 (.one 5 5 (.one 6 3 (.one 7 4 (.one 8 2 (.two 2 3 7 .nil)))))))))
    (.split .hat 4 5 true false .reducible (.split .hat 1 5 false false (.hubcap (.one 0 1 (.one 1
    2 (.one 2 3 (.one 3 3 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 3 .nil)))))))))) (.hubcap
    (.one 0 2 (.one 1 3 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 3 (.two 2 3 5
    .nil))))))))))))))))

theorem hole462_ok :
    checkScript theRedpart theDruleFork [] c2holes goal462.1 goal462.2.1 goal462.2.2 hole462 =
      true := by
  decide +kernel

/-- Goal of hole 463 of the hub size 9 presentation. -/
def goal463 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons6 .pr59 .pr55 (.cons .pr55
    .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr59 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons6 .pr59 .pr55
    (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 463 of the hub size 9 presentation. -/
def hole463 : Script :=
  (.split .hat 4 6 true false .reducible (.split .spoke 1 6 false false (.hubcap (.one 2 2 (.one 3
    2 (.one 4 3 (.one 5 5 (.one 7 5 (.two 0 1 6 (.two 6 8 7 .nil)))))))) (.split .spoke 2 6 false
    false (.hubcap (.one 0 4 (.one 1 2 (.one 2 3 (.one 3 1 (.one 4 3 (.one 5 5 (.one 7 5 (.two 6 8
    7 .nil))))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 4 (.one 3 2 (.one 4 2 (.one 5 4
    (.one 6 3 (.one 7 5 (.one 8 4 (.two 1 2 6 .nil))))))))) (.split .spoke 7 6 false false (.hubcap
    (.one 0 4 (.one 3 2 (.one 4 3 (.one 5 5 (.one 6 3 (.one 7 4 (.one 8 3 (.two 1 2 6 .nil)))))))))
    (.hubcap (.one 0 3 (.one 3 2 (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 3 (.two 1 2 5
    .nil))))))))))))))

theorem hole463_ok :
    checkScript theRedpart theDruleFork [] c2holes goal463.1 goal463.2.1 goal463.2.2 hole463 =
      true := by
  decide +kernel

/-- Goal of hole 464 of the hub size 9 presentation. -/
def goal464 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr77 .pr59 (.cons .pr67 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr59 .pr66 (.cons .pr77 .pr59 (.cons .pr67 .pr56 (.cons6 .pr59 .pr69
    (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 464 of the hub size 9 presentation. -/
def hole464 : Script :=
  (.hubcap (.one 2 2 (.two 0 1 5 (.two 3 6 7 (.two 4 7 8 (.two 5 8 8 .nil))))))

theorem hole464_ok :
    checkScript theRedpart theDruleFork [] c2holes goal464.1 goal464.2.1 goal464.2.2 hole464 =
      true := by
  decide +kernel

/-- Goal of hole 465 of the hub size 9 presentation. -/
def goal465 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr67 .pr59 (.cons .pr77 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr59 .pr66 (.cons .pr66 .pr59 (.cons .pr77 .pr56 (.cons6 .pr59 .pr69
    (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 465 of the hub size 9 presentation. -/
def hole465 : Script :=
  (.hubcap (.one 0 3 (.two 1 6 5 (.two 2 3 6 (.two 4 7 8 (.two 5 8 8 .nil))))))

theorem hole465_ok :
    checkScript theRedpart theDruleFork [] c2holes goal465.1 goal465.2.1 goal465.2.2 hole465 =
      true := by
  decide +kernel

/-- Goal of hole 466 of the hub size 9 presentation. -/
def goal466 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr59 .pr66 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons6 .pr59 .pr69
    (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 466 of the hub size 9 presentation. -/
def hole466 : Script :=
  (.hubcap (.one 0 3 (.one 3 4 (.one 4 3 (.one 5 2 (.one 6 3 (.one 7 5 (.one 8 4 (.two 1 2 6
    .nil)))))))))

theorem hole466_ok :
    checkScript theRedpart theDruleFork [] c2holes goal466.1 goal466.2.1 goal466.2.2 hole466 =
      true := by
  decide +kernel

/-- Goal of hole 467 of the hub size 9 presentation. -/
def goal467 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr59 .pr66 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons6 .pr59 .pr69
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 467 of the hub size 9 presentation. -/
def hole467 : Script :=
  (.hubcap (.one 0 3 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 3 (.one 7 2 (.one 8 3 (.two 1 2 6
    .nil)))))))))

theorem hole467_ok :
    checkScript theRedpart theDruleFork [] c2holes goal467.1 goal467.2.1 goal467.2.2 hole467 =
      true := by
  decide +kernel

/-- Goal of hole 468 of the hub size 9 presentation. -/
def goal468 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr67 .pr59 (.cons .pr67 .pr66 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr59 .pr66 (.cons .pr66 .pr59 (.cons .pr66 .pr66 (.cons6 .pr59 .pr69
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 468 of the hub size 9 presentation. -/
def hole468 : Script :=
  (.hubcap (.one 0 3 (.two 1 2 4 (.two 3 6 7 (.two 4 7 8 (.two 5 8 8 .nil))))))

theorem hole468_ok :
    checkScript theRedpart theDruleFork [] c2holes goal468.1 goal468.2.1 goal468.2.2 hole468 =
      true := by
  decide +kernel

/-- Goal of hole 469 of the hub size 9 presentation. -/
def goal469 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr67 .pr55 (.cons .pr67 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr59 .pr66 (.cons .pr66 .pr55 (.cons .pr66 .pr55 (.cons6 .pr59 .pr69
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 469 of the hub size 9 presentation. -/
def hole469 : Script :=
  (.hubcap (.one 0 2 (.one 5 5 (.one 8 3 (.two 1 2 5 (.two 3 6 7 (.two 4 7 8 .nil)))))))

theorem hole469_ok :
    checkScript theRedpart theDruleFork [] c2holes goal469.1 goal469.2.1 goal469.2.2 hole469 =
      true := by
  decide +kernel

/-- Goal of hole 470 of the hub size 9 presentation. -/
def goal470 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons6 .pr79 .pr69 (.cons .pr55
    .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr59 .pr66 (.cons .pr66 .pr69 (.cons .pr66 .pr55 (.cons6 .pr79 .pr69
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 470 of the hub size 9 presentation. -/
def hole470 : Script :=
  (.hubcap (.one 0 3 (.two 1 2 5 (.two 3 6 6 (.two 4 7 8 (.two 5 8 8 .nil))))))

theorem hole470_ok :
    checkScript theRedpart theDruleFork [] c2holes goal470.1 goal470.2.1 goal470.2.2 hole470 =
      true := by
  decide +kernel

/-- Goal of hole 471 of the hub size 9 presentation. -/
def goal471 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr69
    .nil))))))))), (.cons6 .pr59 .pr66 (.cons .pr66 .pr69 (.cons .pr66 .pr55 (.cons6 .pr56 .pr69
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69
    .nil))))))))))

/-- Hole 471 of the hub size 9 presentation. -/
def hole471 : Script :=
  (.hubcap (.one 5 5 (.two 0 8 5 (.two 1 2 6 (.two 3 6 7 (.two 4 7 7 .nil))))))

theorem hole471_ok :
    checkScript theRedpart theDruleFork [] c2holes goal471.1 goal471.2.1 goal471.2.2 hole471 =
      true := by
  decide +kernel

/-- Goal of hole 472 of the hub size 9 presentation. -/
def goal472 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr79 .pr66 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr79 .pr66 (.cons .pr66 .pr69 (.cons .pr66 .pr55 (.cons6 .pr56 .pr69
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55
    .nil))))))))))

/-- Hole 472 of the hub size 9 presentation. -/
def hole472 : Script :=
  (.hubcap (.one 5 5 (.one 8 3 (.two 0 1 4 (.two 4 7 8 (.two 2 3 7 (.two 2 6 7 (.two 3 6 7
    .nil))))))))

theorem hole472_ok :
    checkScript theRedpart theDruleFork [] c2holes goal472.1 goal472.2.1 goal472.2.2 hole472 =
      true := by
  decide +kernel

/-- Goal of hole 473 of the hub size 9 presentation. -/
def goal473 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr69 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr56 .pr66 (.cons .pr66 .pr69 (.cons .pr66 .pr55 (.cons6 .pr56 .pr69
    (.cons .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55
    .nil))))))))))

/-- Hole 473 of the hub size 9 presentation. -/
def hole473 : Script :=
  (.hubcap (.one 3 3 (.one 4 3 (.one 7 5 (.two 0 6 6 (.two 1 2 5 (.two 5 8 8 .nil)))))))

theorem hole473_ok :
    checkScript theRedpart theDruleFork [] c2holes goal473.1 goal473.2.1 goal473.2.2 hole473 =
      true := by
  decide +kernel

/-- Goal of hole 474 of the hub size 9 presentation. -/
def goal474 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))), (.cons6 .pr56 .pr66 (.cons .pr66 .pr69 (.cons .pr66 .pr55 (.cons6 .pr56 .pr69
    (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55
    .nil))))))))))

/-- Hole 474 of the hub size 9 presentation. -/
def hole474 : Script :=
  (.split .hat 0 5 false false (.hubcap (.one 0 2 (.one 3 4 (.one 4 4 (.one 6 3 (.one 8 3 (.two 1 2
    5 (.two 5 7 9 .nil)))))))) (.split .hat 1 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 6 3
    (.two 2 3 7 (.two 4 8 7 (.two 5 7 8 .nil))))))) (.split .fan1 1 6 true false .reducible (.split
    .spoke 5 6 true false (.hubcap (.one 0 3 (.one 6 3 (.one 8 3 (.two 1 4 7 (.two 2 3 6 (.two 5 7
    8 .nil))))))) (.split .spoke 7 6 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 4
    (.one 4 3 (.one 5 4 (.one 6 2 (.one 7 4 (.one 8 3 .nil)))))))))) (.split .fan1 7 5 true false
    .reducible (.split .hat 3 5 true false (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 4 (.one 4
    3 (.one 7 5 (.one 8 4 (.two 5 6 6 .nil))))))))) (.split .hat 5 5 false false (.hubcap (.one 0 3
    (.one 1 4 (.one 4 3 (.one 5 3 (.one 6 3 (.one 7 5 (.one 8 4 (.two 2 3 5 .nil))))))))) (.hubcap
    (.one 0 3 (.one 1 3 (.one 2 3 (.one 3 3 (.one 4 3 (.one 7 5 (.one 8 4 (.two 5 6 6
    .nil)))))))))))))))))

theorem hole474_ok :
    checkScript theRedpart theDruleFork [] c2holes goal474.1 goal474.2.1 goal474.2.2 hole474 =
      true := by
  decide +kernel

/-- Goal of hole 475 of the hub size 9 presentation. -/
def goal475 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr67 .pr59 (.cons .pr77 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 475 of the hub size 9 presentation. -/
def hole475 : Script :=
  (.hubcap (.two 4 7 8 (.two 5 8 8 (.two 0 1 5 (.two 0 6 7 (.two 1 2 5 (.two 2 3 6 (.two 3 6 6
    .nil))))))))

theorem hole475_ok :
    checkScript theRedpart theDruleFork [] c2holes goal475.1 goal475.2.1 goal475.2.2 hole475 =
      true := by
  decide +kernel

/-- Goal of hole 476 of the hub size 9 presentation. -/
def goal476 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 476 of the hub size 9 presentation. -/
def hole476 : Script :=
  (.hubcap (.two 0 1 6 (.two 4 7 8 (.two 5 8 8 (.two 2 3 5 (.two 2 6 5 (.two 3 6 7 .nil)))))))

theorem hole476_ok :
    checkScript theRedpart theDruleFork [] c2holes goal476.1 goal476.2.1 goal476.2.2 hole476 =
      true := by
  decide +kernel

/-- Goal of hole 477 of the hub size 9 presentation. -/
def goal477 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 477 of the hub size 9 presentation. -/
def hole477 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 4 3 (.one 5 2 (.one 6 3 (.one 7 5 (.one 8 4 (.two 1 2 5
    .nil)))))))))

theorem hole477_ok :
    checkScript theRedpart theDruleFork [] c2holes goal477.1 goal477.2.1 goal477.2.2 hole477 =
      true := by
  decide +kernel

/-- Goal of hole 478 of the hub size 9 presentation. -/
def goal478 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons6 .pr59 .pr69 (.cons .pr55
    .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 478 of the hub size 9 presentation. -/
def hole478 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 3 (.one 7 2 (.one 8 3 (.two 1 2 5
    .nil)))))))))

theorem hole478_ok :
    checkScript theRedpart theDruleFork [] c2holes goal478.1 goal478.2.1 goal478.2.2 hole478 =
      true := by
  decide +kernel

/-- Goal of hole 479 of the hub size 9 presentation. -/
def goal479 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons6 .pr79 .pr69 (.cons .pr55
    .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 479 of the hub size 9 presentation. -/
def hole479 : Script :=
  (.hubcap (.one 0 4 (.two 1 2 4 (.two 3 6 6 (.two 4 7 8 (.two 5 8 8 .nil))))))

theorem hole479_ok :
    checkScript theRedpart theDruleFork [] c2holes goal479.1 goal479.2.1 goal479.2.2 hole479 =
      true := by
  decide +kernel

/-- Goal of hole 480 of the hub size 9 presentation. -/
def goal480 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr59 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons6 .pr56 .pr69 (.cons .pr55
    .pr69 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 480 of the hub size 9 presentation. -/
def hole480 : Script :=
  (.hubcap (.one 3 3 (.one 4 3 (.one 7 5 (.two 0 6 7 (.two 1 2 4 (.two 5 8 8 .nil)))))))

theorem hole480_ok :
    checkScript theRedpart theDruleFork [] c2holes goal480.1 goal480.2.1 goal480.2.2 hole480 =
      true := by
  decide +kernel

/-- Goal of hole 481 of the hub size 9 presentation. -/
def goal481 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons6 .pr56 .pr69 (.cons .pr55
    .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 481 of the hub size 9 presentation. -/
def hole481 : Script :=
  (.hubcap (.one 0 3 (.one 3 4 (.one 6 3 (.two 1 2 5 (.two 4 7 8 (.two 5 8 7 .nil)))))))

theorem hole481_ok :
    checkScript theRedpart theDruleFork [] c2holes goal481.1 goal481.2.1 goal481.2.2 hole481 =
      true := by
  decide +kernel

/-- Goal of hole 482 of the hub size 9 presentation. -/
def goal482 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr55 .pr79 (.cons .pr66 .pr69 (.cons .pr66 .pr56 (.cons6 .pr56 .pr69 (.cons .pr55
    .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 482 of the hub size 9 presentation. -/
def hole482 : Script :=
  (.hubcap (.one 6 3 (.two 0 1 5 (.two 2 3 7 (.two 4 8 7 (.two 5 7 8 .nil))))))

theorem hole482_ok :
    checkScript theRedpart theDruleFork [] c2holes goal482.1 goal482.2.1 goal482.2.2 hole482 =
      true := by
  decide +kernel

/-- Goal of hole 483 of the hub size 9 presentation. -/
def goal483 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr55 .pr79 (.cons .pr66 .pr55 (.cons .pr66 .pr66 (.cons6 .pr56 .pr69 (.cons .pr55
    .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 483 of the hub size 9 presentation. -/
def hole483 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 6 3 (.two 1 2 4 (.two 4 8 7 (.two 5 7 8 .nil)))))))

theorem hole483_ok :
    checkScript theRedpart theDruleFork [] c2holes goal483.1 goal483.2.1 goal483.2.2 hole483 =
      true := by
  decide +kernel

/-- Goal of hole 484 of the hub size 9 presentation. -/
def goal484 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr55 .pr79 (.cons .pr66 .pr55 (.cons .pr66 .pr55 (.cons6 .pr56 .pr69 (.cons .pr55
    .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil))))))))))

/-- Hole 484 of the hub size 9 presentation. -/
def hole484 : Script :=
  (.split .fan1 1 6 true false .reducible (.split .spoke 5 6 true false (.hubcap (.one 0 4 (.one 6
    3 (.one 8 3 (.two 1 4 6 (.two 2 3 6 (.two 5 7 8 .nil))))))) (.split .spoke 7 6 false false
    (.hubcap (.one 0 4 (.one 1 3 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 4 (.one 6 2 (.one 7 4 (.one
    8 3 .nil)))))))))) (.split .hat 3 5 true false (.hubcap (.one 0 4 (.one 1 2 (.one 2 2 (.one 3 4
    (.one 4 3 (.one 6 3 (.one 8 4 (.two 5 7 8 .nil))))))))) (.split .hat 5 5 false false (.hubcap
    (.one 0 4 (.one 1 3 (.one 4 3 (.one 5 3 (.one 6 3 (.one 7 5 (.one 8 4 (.two 2 3 5 .nil)))))))))
    (.hubcap (.one 0 4 (.one 1 2 (.one 2 3 (.one 3 3 (.one 4 3 (.one 6 3 (.one 8 4 (.two 5 7 8
    .nil))))))))))))))

theorem hole484_ok :
    checkScript theRedpart theDruleFork [] c2holes goal484.1 goal484.2.1 goal484.2.2 hole484 =
      true := by
  decide +kernel

/-- Goal of hole 485 of the hub size 9 presentation. -/
def goal485 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 485 of the hub size 9 presentation. -/
def hole485 : Script :=
  (.similar 0 2 false)

theorem hole485_ok :
    checkScript theRedpart theDruleFork [] c2holes goal485.1 goal485.2.1 goal485.2.2 hole485 =
      true := by
  decide +kernel

/-- Goal of hole 486 of the hub size 9 presentation. -/
def goal486 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 486 of the hub size 9 presentation. -/
def hole486 : Script :=
  (.hubcap (.one 0 4 (.one 5 4 (.one 6 4 (.one 7 5 (.one 8 3 (.two 1 2 4 (.two 3 4 6 .nil))))))))

theorem hole486_ok :
    checkScript theRedpart theDruleFork [] c2holes goal486.1 goal486.2.1 goal486.2.2 hole486 =
      true := by
  decide +kernel

/-- Goal of hole 487 of the hub size 9 presentation. -/
def goal487 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 487 of the hub size 9 presentation. -/
def hole487 : Script :=
  (.hubcap (.one 0 3 (.one 1 4 (.one 7 5 (.two 2 3 4 (.two 4 5 7 (.two 6 8 7 .nil)))))))

theorem hole487_ok :
    checkScript theRedpart theDruleFork [] c2holes goal487.1 goal487.2.1 goal487.2.2 hole487 =
      true := by
  decide +kernel

/-- Goal of hole 488 of the hub size 9 presentation. -/
def goal488 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 488 of the hub size 9 presentation. -/
def hole488 : Script :=
  (.hubcap (.one 2 4 (.one 3 2 (.one 7 5 (.two 0 1 5 (.two 4 5 7 (.two 6 8 7 .nil)))))))

theorem hole488_ok :
    checkScript theRedpart theDruleFork [] c2holes goal488.1 goal488.2.1 goal488.2.2 hole488 =
      true := by
  decide +kernel

/-- Goal of hole 489 of the hub size 9 presentation. -/
def goal489 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 489 of the hub size 9 presentation. -/
def hole489 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 7 5 (.two 1 2 5 (.two 4 5 5 (.two 6 8 7 .nil)))))))

theorem hole489_ok :
    checkScript theRedpart theDruleFork [] c2holes goal489.1 goal489.2.1 goal489.2.2 hole489 =
      true := by
  decide +kernel

/-- Goal of hole 490 of the hub size 9 presentation. -/
def goal490 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 490 of the hub size 9 presentation. -/
def hole490 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 7 5 (.two 2 3 4 (.two 4 5 6 (.two 6 8 7 .nil)))))))

theorem hole490_ok :
    checkScript theRedpart theDruleFork [] c2holes goal490.1 goal490.2.1 goal490.2.2 hole490 =
      true := by
  decide +kernel

/-- Goal of hole 491 of the hub size 9 presentation. -/
def goal491 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 491 of the hub size 9 presentation. -/
def hole491 : Script :=
  (.hubcap (.one 0 4 (.one 3 3 (.one 6 3 (.one 7 5 (.one 8 4 (.two 1 2 6 (.two 4 5 5 .nil))))))))

theorem hole491_ok :
    checkScript theRedpart theDruleFork [] c2holes goal491.1 goal491.2.1 goal491.2.2 hole491 =
      true := by
  decide +kernel

/-- Goal of hole 492 of the hub size 9 presentation. -/
def goal492 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 492 of the hub size 9 presentation. -/
def hole492 : Script :=
  (.hubcap (.one 0 4 (.one 3 3 (.one 6 3 (.one 7 4 (.one 8 3 (.two 1 2 6 (.two 4 5 7 .nil))))))))

theorem hole492_ok :
    checkScript theRedpart theDruleFork [] c2holes goal492.1 goal492.2.1 goal492.2.2 hole492 =
      true := by
  decide +kernel

/-- Goal of hole 493 of the hub size 9 presentation. -/
def goal493 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 493 of the hub size 9 presentation. -/
def hole493 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 2 3 (.one 3 3 (.one 7 5 (.two 4 5 7 (.two 6 8 7 .nil))))))))

theorem hole493_ok :
    checkScript theRedpart theDruleFork [] c2holes goal493.1 goal493.2.1 goal493.2.2 hole493 =
      true := by
  decide +kernel

/-- Goal of hole 494 of the hub size 9 presentation. -/
def goal494 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 494 of the hub size 9 presentation. -/
def hole494 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 2 (.one 3 3 (.one 7 5 (.two 4 5 7 (.two 6 8 7 .nil))))))))

theorem hole494_ok :
    checkScript theRedpart theDruleFork [] c2holes goal494.1 goal494.2.1 goal494.2.2 hole494 =
      true := by
  decide +kernel

/-- Goal of hole 495 of the hub size 9 presentation. -/
def goal495 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr79 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 495 of the hub size 9 presentation. -/
def hole495 : Script :=
  (.hubcap (.one 0 4 (.one 3 2 (.one 7 5 (.two 1 2 5 (.two 4 5 7 (.two 6 8 7 .nil)))))))

theorem hole495_ok :
    checkScript theRedpart theDruleFork [] c2holes goal495.1 goal495.2.1 goal495.2.2 hole495 =
      true := by
  decide +kernel

/-- Goal of hole 496 of the hub size 9 presentation. -/
def goal496 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr56 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 496 of the hub size 9 presentation. -/
def hole496 : Script :=
  (.split .hat 4 6 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 3 (.one 3 2 (.one 7 5 (.two 4 5
    5 (.two 6 8 7 .nil)))))))) (.split .hat 5 6 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 3
    (.one 5 3 (.one 7 5 (.two 3 4 4 (.two 6 8 7 .nil)))))))) (.split .hat 6 6 false false (.hubcap
    (.one 0 4 (.one 3 3 (.one 6 3 (.one 7 5 (.one 8 4 (.two 1 2 6 (.two 4 5 5 .nil)))))))) (.split
    .fan1 5 5 true false .reducible (.split .hat 6 5 false false (.hubcap (.one 0 4 (.one 5 3 (.one
    6 3 (.one 7 5 (.one 8 4 (.two 1 2 6 (.two 3 4 5 .nil)))))))) (.split .hat 2 5 false false
    (.hubcap (.one 3 3 (.two 0 7 8 (.two 1 2 5 (.two 4 5 7 (.two 6 8 7 .nil)))))) (.split .hat 1 5
    true false (.hubcap (.one 1 3 (.two 0 6 7 (.two 2 3 5 (.two 4 5 7 (.two 7 8 8 .nil))))))
    (.split .hat 3 5 false false (.hubcap (.two 2 3 5 (.two 4 5 7 (.two 6 8 7 (.two 0 1 7 (.two 0 7
    8 (.two 1 7 8 .nil))))))) (.hubcap (.one 0 4 (.one 2 3 (.one 5 4 (.two 1 7 7 (.two 3 4 5 (.two
    6 8 7 .nil)))))))))))))))

theorem hole496_ok :
    checkScript theRedpart theDruleFork [] c2holes goal496.1 goal496.2.1 goal496.2.2 hole496 =
      true := by
  decide +kernel

/-- Goal of hole 497 of the hub size 9 presentation. -/
def goal497 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 497 of the hub size 9 presentation. -/
def hole497 : Script :=
  (.similar 0 2 false)

theorem hole497_ok :
    checkScript theRedpart theDruleFork [] c2holes goal497.1 goal497.2.1 goal497.2.2 hole497 =
      true := by
  decide +kernel

/-- Goal of hole 498 of the hub size 9 presentation. -/
def goal498 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 498 of the hub size 9 presentation. -/
def hole498 : Script :=
  (.similar 2 5 false)

theorem hole498_ok :
    checkScript theRedpart theDruleFork [] c2holes goal498.1 goal498.2.1 goal498.2.2 hole498 =
      true := by
  decide +kernel

/-- Goal of hole 499 of the hub size 9 presentation. -/
def goal499 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 499 of the hub size 9 presentation. -/
def hole499 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 4 4 (.one 7 4 (.one 8 3 (.two 1 2 5 (.two 5 6 6 .nil))))))))

theorem hole499_ok :
    checkScript theRedpart theDruleFork [] c2holes goal499.1 goal499.2.1 goal499.2.2 hole499 =
      true := by
  decide +kernel

/-- Goal of hole 500 of the hub size 9 presentation. -/
def goal500 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 500 of the hub size 9 presentation. -/
def hole500 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8
    4 .nil))))))))))

theorem hole500_ok :
    checkScript theRedpart theDruleFork [] c2holes goal500.1 goal500.2.1 goal500.2.2 hole500 =
      true := by
  decide +kernel

/-- The goals of the holes of part 12. -/
def part12Holes : List ScriptGoal :=
  [goal441, goal442, goal443, goal444, goal445, goal446, goal447, goal448, goal449, goal450,
    goal451, goal452, goal453, goal454, goal455, goal456, goal457, goal458, goal459, goal460,
    goal461, goal462, goal463, goal464, goal465, goal466, goal467, goal468, goal469, goal470,
    goal471, goal472, goal473, goal474, goal475, goal476, goal477, goal478, goal479, goal480,
    goal481, goal482, goal483, goal484, goal485, goal486, goal487, goal488, goal489, goal490,
    goal491, goal492, goal493, goal494, goal495, goal496, goal497, goal498, goal499, goal500]

theorem part12Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part12Holes, g.Holds := by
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present9
