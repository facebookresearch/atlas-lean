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
# Presentation for hub size 9, part 9

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): subtrees of the presentation script for hub size 9, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Goal of hole 325 of the hub size 9 presentation. -/
def goal325 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 325 of the hub size 9 presentation. -/
def hole325 : Script :=
  (.hubcap (.one 0 4 (.one 1 3 (.one 2 3 (.one 3 0 (.one 4 3 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8
    4 .nil))))))))))

theorem hole325_ok :
    checkScript theRedpart theDruleFork [] c2holes goal325.1 goal325.2.1 goal325.2.2 hole325 =
      true := by
  decide +kernel

/-- Goal of hole 326 of the hub size 9 presentation. -/
def goal326 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr99 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr99 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 326 of the hub size 9 presentation. -/
def hole326 : Script :=
  (.hubcapCut (.one 1 3 (.one 3 3 (.one 4 0 (.one 5 3 (.one 6 5 (.one 7 4 (.one 8 4 (.two 0 2 8
    .nil)))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 385) (.node (.hole
    386) (.node (.hole 387) (.node (.hole 388) (.node (.hole 389) (.node (.hole 390) (.node (.hole
    391) (.node (.hole 392) (.node (.hole 393) (.node (.hole 394) (.node (.hole 395) (.node (.hole
    396) (.node (.hole 397) (.node (.hole 398) (.node (.hole 399) (.hole 400))))))))))))))))])

theorem hole326_ok :
    checkScript theRedpart theDruleFork [] c2holes goal326.1 goal326.2.1 goal326.2.2 hole326 =
      true := by
  decide +kernel

/-- Goal of hole 327 of the hub size 9 presentation. -/
def goal327 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr67 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 327 of the hub size 9 presentation. -/
def hole327 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 2 (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8
    4 .nil))))))))))

theorem hole327_ok :
    checkScript theRedpart theDruleFork [] c2holes goal327.1 goal327.2.1 goal327.2.2 hole327 =
      true := by
  decide +kernel

/-- Goal of hole 328 of the hub size 9 presentation. -/
def goal328 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr88 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 328 of the hub size 9 presentation. -/
def hole328 : Script :=
  (.hubcap (.one 0 4 (.one 1 3 (.one 2 4 (.one 3 2 (.one 4 0 (.one 5 3 (.one 6 5 (.one 7 4 (.one 8
    4 .nil))))))))))

theorem hole328_ok :
    checkScript theRedpart theDruleFork [] c2holes goal328.1 goal328.2.1 goal328.2.2 hole328 =
      true := by
  decide +kernel

/-- Goal of hole 329 of the hub size 9 presentation. -/
def goal329 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr77 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 329 of the hub size 9 presentation. -/
def hole329 : Script :=
  (.hubcap (.one 0 4 (.one 1 3 (.one 2 4 (.one 7 4 (.one 8 4 (.two 3 4 5 (.two 5 6 6 .nil))))))))

theorem hole329_ok :
    checkScript theRedpart theDruleFork [] c2holes goal329.1 goal329.2.1 goal329.2.2 hole329 =
      true := by
  decide +kernel

/-- Goal of hole 330 of the hub size 9 presentation. -/
def goal330 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr56 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 330 of the hub size 9 presentation. -/
def hole330 : Script :=
  (.hubcap (.one 0 4 (.one 1 3 (.one 2 4 (.one 5 3 (.one 8 4 (.two 3 4 7 (.two 6 7 5 .nil))))))))

theorem hole330_ok :
    checkScript theRedpart theDruleFork [] c2holes goal330.1 goal330.2.1 goal330.2.2 hole330 =
      true := by
  decide +kernel

/-- Goal of hole 331 of the hub size 9 presentation. -/
def goal331 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 331 of the hub size 9 presentation. -/
def hole331 : Script :=
  (.hubcap (.one 0 0 (.one 1 3 (.one 2 4 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 4 (.two 3 4 7
    .nil)))))))))

theorem hole331_ok :
    checkScript theRedpart theDruleFork [] c2holes goal331.1 goal331.2.1 goal331.2.2 hole331 =
      true := by
  decide +kernel

/-- Goal of hole 332 of the hub size 9 presentation. -/
def goal332 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 332 of the hub size 9 presentation. -/
def hole332 : Script :=
  (.hubcap (.one 1 2 (.one 2 4 (.one 6 4 (.one 7 4 (.one 8 4 (.two 0 5 7 (.two 3 4 5 .nil))))))))

theorem hole332_ok :
    checkScript theRedpart theDruleFork [] c2holes goal332.1 goal332.2.1 goal332.2.2 hole332 =
      true := by
  decide +kernel

/-- Goal of hole 333 of the hub size 9 presentation. -/
def goal333 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 333 of the hub size 9 presentation. -/
def hole333 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 1 3 (.one 4 4 (.one 6 4 (.one 7 4 (.one 8 4 (.two 0
    5 6 (.two 2 3 5 .nil)))))))) (.split .spoke 5 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one
    2 4 (.one 7 4 (.one 8 4 (.two 3 4 6 (.two 5 6 5 .nil)))))))) (.split .spoke 6 6 true false
    (.similar 0 2 true) (.split .spoke 0 7 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 4 (.one
    5 3 (.one 6 3 (.one 7 4 (.one 8 4 (.two 3 4 7 .nil))))))))) (.split .spoke 3 6 false false
    (.hubcap (.one 0 4 (.one 1 3 (.one 2 3 (.one 5 3 (.one 6 3 (.one 7 4 (.one 8 4 (.two 3 4 6
    .nil))))))))) (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 1 3 (.one 4 4 (.one 5 3
    (.one 6 3 (.one 7 4 (.one 8 4 (.two 2 3 6 .nil))))))))) (.split .hat 2 5 false false (.hubcap
    (.one 0 4 (.one 1 2 (.one 2 3 (.one 5 3 (.one 6 3 (.one 7 4 (.one 8 4 (.two 3 4 7 .nil)))))))))
    (.split .fan1 2 5 true false .reducible (.split .hat 3 5 false false (.hubcap (.one 1 3 (.one 2
    3 (.one 5 3 (.one 6 3 (.one 8 4 (.two 0 7 7 (.two 3 4 7 .nil)))))))) (.hubcap (.one 1 3 (.one 2
    4 (.one 5 3 (.one 6 3 (.one 8 4 (.two 0 7 7 (.two 3 4 6 .nil)))))))))))))))))

theorem hole333_ok :
    checkScript theRedpart theDruleFork [] c2holes goal333.1 goal333.2.1 goal333.2.2 hole333 =
      true := by
  decide +kernel

/-- Goal of hole 334 of the hub size 9 presentation. -/
def goal334 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 334 of the hub size 9 presentation. -/
def hole334 : Script :=
  (.hubcap (.one 0 0 (.one 1 3 (.one 2 4 (.one 6 5 (.one 7 4 (.two 3 4 7 (.two 5 8 7 .nil))))))))

theorem hole334_ok :
    checkScript theRedpart theDruleFork [] c2holes goal334.1 goal334.2.1 goal334.2.2 hole334 =
      true := by
  decide +kernel

/-- Goal of hole 335 of the hub size 9 presentation. -/
def goal335 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 335 of the hub size 9 presentation. -/
def hole335 : Script :=
  (.hubcapCut (.one 1 2 (.one 2 4 (.one 7 4 (.two 0 6 8 (.two 3 4 5 (.two 5 8 7 .nil)))))) [.leaf,
    .leaf, .leaf, (.node (.hole 401) (.node (.hole 402) (.node (.hole 403) (.node (.hole 404)
    (.node (.hole 405) (.node (.hole 406) (.node (.hole 407) (.node (.hole 408) (.node (.hole 409)
    (.node (.hole 410) (.node (.hole 411) (.node (.hole 412) (.node (.hole 413) (.node (.hole 414)
    (.node (.hole 415) (.hole 416)))))))))))))))), .leaf, .leaf])

theorem hole335_ok :
    checkScript theRedpart theDruleFork [] c2holes goal335.1 goal335.2.1 goal335.2.2 hole335 =
      true := by
  decide +kernel

/-- Goal of hole 336 of the hub size 9 presentation. -/
def goal336 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr79 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 (.cons .pr67 .pr59
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 336 of the hub size 9 presentation. -/
def hole336 : Script :=
  (.hubcapCut (.one 1 3 (.one 2 3 (.one 7 4 (.two 0 6 8 (.two 3 4 5 (.two 5 8 7 .nil)))))) [.leaf,
    .leaf, .leaf, (.node (.hole 417) (.node (.hole 418) (.node (.hole 419) (.node (.hole 420)
    (.node (.hole 421) (.node (.hole 422) (.node (.hole 423) (.node (.hole 424) (.node (.hole 425)
    (.node (.hole 426) (.node (.hole 427) (.node (.hole 428) (.node (.hole 429) (.node (.hole 430)
    (.node (.hole 431) (.hole 432)))))))))))))))), .leaf, .leaf])

theorem hole336_ok :
    checkScript theRedpart theDruleFork [] c2holes goal336.1 goal336.2.1 goal336.2.2 hole336 =
      true := by
  decide +kernel

/-- Goal of hole 337 of the hub size 9 presentation. -/
def goal337 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr79
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 337 of the hub size 9 presentation. -/
def hole337 : Script :=
  (.hubcapCut (.one 1 3 (.one 4 3 (.one 7 4 (.two 0 6 8 (.two 2 3 5 (.two 5 8 7 .nil)))))) [.leaf,
    .leaf, .leaf, (.node (.hole 433) (.node (.hole 434) (.node (.hole 435) (.node (.hole 436)
    (.node (.hole 437) (.node (.hole 438) (.node (.hole 439) (.node (.hole 440) (.node (.hole 441)
    (.node (.hole 442) (.node (.hole 443) (.node (.hole 444) (.node (.hole 445) (.node (.hole 446)
    (.node (.hole 447) (.hole 448)))))))))))))))), .leaf, .leaf])

theorem hole337_ok :
    checkScript theRedpart theDruleFork [] c2holes goal337.1 goal337.2.1 goal337.2.2 hole337 =
      true := by
  decide +kernel

/-- Goal of hole 338 of the hub size 9 presentation. -/
def goal338 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 338 of the hub size 9 presentation. -/
def hole338 : Script :=
  (.hubcapCut (.one 1 2 (.one 2 2 (.one 7 4 (.two 0 6 8 (.two 3 4 7 (.two 5 8 7 .nil)))))) [.leaf,
    .leaf, .leaf, (.node (.hole 449) (.node (.hole 450) (.node (.hole 451) (.node (.hole 452)
    (.node (.hole 453) (.node (.hole 454) (.node (.hole 455) (.node (.hole 456) (.node (.hole 457)
    (.node (.hole 458) (.node (.hole 459) (.node (.hole 460) (.node (.hole 461) (.node (.hole 462)
    (.node (.hole 463) (.hole 464)))))))))))))))), .leaf, .leaf])

theorem hole338_ok :
    checkScript theRedpart theDruleFork [] c2holes goal338.1 goal338.2.1 goal338.2.2 hole338 =
      true := by
  decide +kernel

/-- Goal of hole 339 of the hub size 9 presentation. -/
def goal339 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr69 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 339 of the hub size 9 presentation. -/
def hole339 : Script :=
  (.hubcapCut (.one 1 2 (.one 2 3 (.one 7 4 (.two 0 6 8 (.two 3 4 6 (.two 5 8 7 .nil)))))) [.leaf,
    .leaf, .leaf, (.node (.hole 465) (.node (.hole 466) (.node (.hole 467) (.node (.hole 468)
    (.node (.hole 469) (.node (.hole 470) (.node (.hole 471) (.node (.hole 472) (.node (.hole 473)
    (.hole 474)))))))))), .leaf, .leaf])

theorem hole339_ok :
    checkScript theRedpart theDruleFork [] c2holes goal339.1 goal339.2.1 goal339.2.2 hole339 =
      true := by
  decide +kernel

/-- Goal of hole 340 of the hub size 9 presentation. -/
def goal340 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr55 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 340 of the hub size 9 presentation. -/
def hole340 : Script :=
  (.split .spoke 0 7 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 4 (.one 7 4 (.one 8 4 (.two 3
    4 6 (.two 5 6 7 .nil)))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one
    4 2 (.one 7 4 (.one 8 4 (.two 2 3 6 (.two 5 6 7 .nil)))))))) (.split .spoke 4 6 false false
    (.hubcap (.one 0 4 (.one 1 3 (.one 2 4 (.one 3 2 (.one 4 4 (.one 7 4 (.one 8 4 (.two 5 6 5
    .nil))))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 4 (.one 3 4
    (.one 8 4 (.two 4 5 4 (.two 6 7 7 .nil)))))))) (.split .fan1 6 5 true false .reducible (.split
    .hat 1 5 false false (.hubcap (.one 0 3 (.one 1 3 (.one 4 3 (.one 7 4 (.one 8 4 (.two 2 3 6
    (.two 5 6 7 .nil)))))))) (.hubcap (.one 1 3 (.one 6 4 (.one 7 4 (.two 0 8 7 (.two 2 3 7 (.two 4
    5 5 .nil)))))))))))))

theorem hole340_ok :
    checkScript theRedpart theDruleFork [] c2holes goal340.1 goal340.2.1 goal340.2.2 hole340 =
      true := by
  decide +kernel

/-- Goal of hole 341 of the hub size 9 presentation. -/
def goal341 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr55 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 341 of the hub size 9 presentation. -/
def hole341 : Script :=
  (.similar 1 2 true)

theorem hole341_ok :
    checkScript theRedpart theDruleFork [] c2holes goal341.1 goal341.2.1 goal341.2.2 hole341 =
      true := by
  decide +kernel

/-- Goal of hole 342 of the hub size 9 presentation. -/
def goal342 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr79 (.cons .pr55 .pr59 (.cons6 .pr55 .pr69 (.cons .pr67 .pr56 (.cons .pr67 .pr56
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 342 of the hub size 9 presentation. -/
def hole342 : Script :=
  (.similar 0 2 true)

theorem hole342_ok :
    checkScript theRedpart theDruleFork [] c2holes goal342.1 goal342.2.1 goal342.2.2 hole342 =
      true := by
  decide +kernel

/-- Goal of hole 343 of the hub size 9 presentation. -/
def goal343 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr56 (.cons .pr55 .pr59 (.cons6 .pr55 .pr69 (.cons .pr77 .pr56 (.cons .pr67 .pr56
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 343 of the hub size 9 presentation. -/
def hole343 : Script :=
  (.hubcap (.one 1 3 (.one 2 3 (.one 5 3 (.one 7 4 (.one 8 4 (.two 0 6 7 (.two 3 4 6 .nil))))))))

theorem hole343_ok :
    checkScript theRedpart theDruleFork [] c2holes goal343.1 goal343.2.1 goal343.2.2 hole343 =
      true := by
  decide +kernel

/-- Goal of hole 344 of the hub size 9 presentation. -/
def goal344 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr56 (.cons .pr55 .pr59 (.cons6 .pr55 .pr69 (.cons .pr66 .pr56 (.cons .pr67 .pr56
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 344 of the hub size 9 presentation. -/
def hole344 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 4 (.one 5 2 (.one 6 4 (.one 7
    4 (.one 8 4 (.two 3 4 5 .nil))))))))) (.split .spoke 0 7 false false (.hubcap (.one 1 3 (.one 2
    4 (.one 5 3 (.one 6 4 (.one 8 4 (.two 0 7 5 (.two 3 4 7 .nil)))))))) (.split .hat 1 5 false
    false (.hubcap (.one 1 3 (.one 4 4 (.one 5 3 (.one 7 4 (.one 8 4 (.two 0 6 6 (.two 2 3 6
    .nil)))))))) (.split .fan1 0 5 true false .reducible (.split .fan1 3 5 true false .reducible
    (.split .hat 5 5 false false (.hubcap (.one 1 3 (.one 2 4 (.one 5 2 (.one 7 4 (.one 8 4 (.two 0
    6 7 (.two 3 4 6 .nil)))))))) (.split .fan1 4 5 true false .reducible (.split .hat 3 5 false
    false (.hubcap (.one 1 3 (.one 2 3 (.one 5 3 (.two 0 7 7 (.two 3 4 7 (.two 6 8 7 .nil)))))))
    (.hubcap (.one 1 3 (.one 2 4 (.one 5 3 (.two 0 7 7 (.two 3 4 6 (.two 6 8 7 .nil)))))))))))))))

theorem hole344_ok :
    checkScript theRedpart theDruleFork [] c2holes goal344.1 goal344.2.1 goal344.2.2 hole344 =
      true := by
  decide +kernel

/-- Goal of hole 345 of the hub size 9 presentation. -/
def goal345 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 345 of the hub size 9 presentation. -/
def hole345 : Script :=
  .reducible

theorem hole345_ok :
    checkScript theRedpart theDruleFork [] c2holes goal345.1 goal345.2.1 goal345.2.2 hole345 =
      true := by
  decide +kernel

/-- Goal of hole 346 of the hub size 9 presentation. -/
def goal346 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr79 .pr55 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 346 of the hub size 9 presentation. -/
def hole346 : Script :=
  .reducible

theorem hole346_ok :
    checkScript theRedpart theDruleFork [] c2holes goal346.1 goal346.2.1 goal346.2.2 hole346 =
      true := by
  decide +kernel

/-- Goal of hole 347 of the hub size 9 presentation. -/
def goal347 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr79 .pr69 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 347 of the hub size 9 presentation. -/
def hole347 : Script :=
  (.hubcapCut (.one 1 2 (.one 3 3 (.one 5 4 (.one 7 4 (.one 8 4 (.two 0 2 5 (.two 4 6 8 .nil)))))))
    [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 475) (.node (.hole 476) (.node (.hole
    477) (.node (.hole 478) (.node (.hole 479) (.node (.hole 480) (.node (.hole 481) (.node (.hole
    482) (.node (.hole 483) (.node (.hole 484) (.node (.hole 485) (.node (.hole 486) (.node (.hole
    487) (.node (.hole 488) (.node (.hole 489) (.node (.hole 490) (.node (.hole 491) (.node (.hole
    492) (.node (.hole 493) (.node (.hole 494) (.node (.hole 495) (.node (.hole 496) (.node (.hole
    497) (.hole 498))))))))))))))))))))))))])

theorem hole347_ok :
    checkScript theRedpart theDruleFork [] c2holes goal347.1 goal347.2.1 goal347.2.2 hole347 =
      true := by
  decide +kernel

/-- Goal of hole 348 of the hub size 9 presentation. -/
def goal348 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr79 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 348 of the hub size 9 presentation. -/
def hole348 : Script :=
  (.hubcap (.one 1 3 (.one 3 3 (.one 5 3 (.one 7 4 (.one 8 4 (.two 0 2 7 (.two 4 6 6 .nil))))))))

theorem hole348_ok :
    checkScript theRedpart theDruleFork [] c2holes goal348.1 goal348.2.1 goal348.2.2 hole348 =
      true := by
  decide +kernel

/-- Goal of hole 349 of the hub size 9 presentation. -/
def goal349 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr79 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 349 of the hub size 9 presentation. -/
def hole349 : Script :=
  (.hubcap (.one 1 3 (.one 3 4 (.one 4 5 (.one 5 3 (.one 6 0 (.one 7 4 (.one 8 4 (.two 0 2 7
    .nil)))))))))

theorem hole349_ok :
    checkScript theRedpart theDruleFork [] c2holes goal349.1 goal349.2.1 goal349.2.2 hole349 =
      true := by
  decide +kernel

/-- Goal of hole 350 of the hub size 9 presentation. -/
def goal350 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr99 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr57 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 350 of the hub size 9 presentation. -/
def hole350 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 0 (.one 1 2 (.one 2 4 (.one 3 3 (.one 4 5 (.one 7
    4 (.one 8 4 (.two 5 6 8 .nil))))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 0 (.one 1
    3 (.one 2 5 (.one 3 3 (.one 6 5 (.one 7 4 (.one 8 4 (.two 4 5 6 .nil))))))))) (.split .spoke 5
    5 false false (.hubcap (.one 0 0 (.one 1 3 (.one 2 5 (.one 3 4 (.one 4 4 (.one 7 4 (.one 8 4
    (.two 5 6 6 .nil))))))))) (.hubcap (.one 0 0 (.one 1 3 (.one 2 5 (.one 3 4 (.one 5 3 (.one 7 4
    (.one 8 4 (.two 4 6 7 .nil))))))))))))

theorem hole350_ok :
    checkScript theRedpart theDruleFork [] c2holes goal350.1 goal350.2.1 goal350.2.2 hole350 =
      true := by
  decide +kernel

/-- Goal of hole 351 of the hub size 9 presentation. -/
def goal351 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr78 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr77 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 351 of the hub size 9 presentation. -/
def hole351 : Script :=
  (.split .spoke 0 7 false false (.hubcap (.one 0 1 (.one 1 3 (.one 2 5 (.one 3 4 (.one 4 3 (.one 7
    4 (.one 8 4 (.two 5 6 6 .nil))))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 1
    2 (.one 2 4 (.one 3 3 (.one 4 3 (.one 7 4 (.one 8 4 (.two 5 6 6 .nil))))))))) (.split .hat 0 6
    true false .reducible (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 5
    (.one 3 3 (.one 4 3 (.one 5 2 (.one 6 3 (.one 7 4 (.one 8 4 .nil)))))))))) (.split .spoke 6 6
    false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 5 (.one 3 4 (.one 4 3 (.one 5 2 (.one 6 2
    (.one 7 4 (.one 8 4 .nil)))))))))) (.split .hat 1 5 false false (.hubcap (.one 0 1 (.one 1 3
    (.one 2 5 (.one 3 4 (.one 4 3 (.one 7 4 (.one 8 4 (.two 5 6 6 .nil))))))))) (.hubcap (.one 0 3
    (.one 1 2 (.one 2 4 (.one 3 4 (.one 4 3 (.one 7 4 (.one 8 4 (.two 5 6 6 .nil)))))))))))))))

theorem hole351_ok :
    checkScript theRedpart theDruleFork [] c2holes goal351.1 goal351.2.1 goal351.2.2 hole351 =
      true := by
  decide +kernel

/-- Goal of hole 352 of the hub size 9 presentation. -/
def goal352 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr78 .pr69 (.cons .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr56 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 352 of the hub size 9 presentation. -/
def hole352 : Script :=
  (.split .spoke 2 6 false false (.hubcapCut (.one 0 2 (.one 1 2 (.one 2 4 (.one 7 4 (.one 8 4
    (.two 3 5 6 (.two 4 6 8 .nil))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole
    499) (.node (.hole 500) (.node (.hole 501) (.node (.hole 502) (.node (.hole 503) (.node (.hole
    504) (.node (.hole 505) (.node (.hole 506) (.node (.hole 507) (.node (.hole 508) (.node (.hole
    509) (.node (.hole 510) (.hole 511)))))))))))))]) (.split .spoke 4 6 false false (.hubcapCut
    (.one 0 1 (.one 1 3 (.one 3 3 (.one 7 4 (.one 8 4 (.two 2 5 7 (.two 4 6 8 .nil))))))) [.leaf,
    .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 512) (.node (.hole 513) (.node (.hole 514)
    (.node (.hole 515) (.hole 516)))))]) (.split .spoke 5 5 false false (.hubcap (.one 2 5 (.one 3
    4 (.one 4 4 (.one 7 4 (.one 8 4 (.two 0 1 3 (.two 5 6 6 .nil)))))))) (.hubcap (.one 2 5 (.one 3
    4 (.one 5 3 (.one 7 4 (.one 8 4 (.two 0 1 3 (.two 4 6 7 .nil)))))))))))

theorem hole352_ok :
    checkScript theRedpart theDruleFork [] c2holes goal352.1 goal352.2.1 goal352.2.2 hole352 =
      true := by
  decide +kernel

/-- Goal of hole 353 of the hub size 9 presentation. -/
def goal353 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr78 .pr69 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr56 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 353 of the hub size 9 presentation. -/
def hole353 : Script :=
  (.hubcap (.one 4 5 (.one 5 3 (.one 6 1 (.one 7 4 (.one 8 4 (.two 0 2 7 (.two 1 3 6 .nil))))))))

theorem hole353_ok :
    checkScript theRedpart theDruleFork [] c2holes goal353.1 goal353.2.1 goal353.2.2 hole353 =
      true := by
  decide +kernel

/-- Goal of hole 354 of the hub size 9 presentation. -/
def goal354 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr88 .pr69 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 354 of the hub size 9 presentation. -/
def hole354 : Script :=
  (.split .spoke 2 6 false false (.hubcapCut (.one 0 1 (.one 1 2 (.one 2 4 (.one 3 3 (.one 5 4
    (.one 7 4 (.one 8 4 (.two 4 6 8 .nil)))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf,
    (.node (.hole 517) (.node (.hole 518) (.node (.hole 519) (.node (.hole 520) (.node (.hole 521)
    (.node (.hole 522) (.node (.hole 523) (.node (.hole 524) (.node (.hole 525) (.node (.hole 526)
    (.node (.hole 527) (.hole 528))))))))))))]) (.split .spoke 5 5 false false (.hubcap (.one 0 1
    (.one 1 3 (.one 4 4 (.one 7 4 (.one 8 4 (.two 2 3 8 (.two 5 6 6 .nil)))))))) (.split .spoke 6 6
    true false (.similar 1 2 true) (.split .hat 6 5 false false (.similar 0 2 true) (.hubcap (.one
    0 1 (.one 1 3 (.one 2 5 (.one 3 4 (.one 5 2 (.one 7 4 (.one 8 4 (.two 4 6 7 .nil)))))))))))))

theorem hole354_ok :
    checkScript theRedpart theDruleFork [] c2holes goal354.1 goal354.2.1 goal354.2.2 hole354 =
      true := by
  decide +kernel

/-- Goal of hole 355 of the hub size 9 presentation. -/
def goal355 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr55 .nil))))))))),
    (.cons .pr77 .pr69 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 355 of the hub size 9 presentation. -/
def hole355 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 1 2 (.one 3 3 (.one 4 4 (.one 5 2 (.one 6 4 (.one 7
    4 (.one 8 4 (.two 0 2 7 .nil))))))))) (.split .spoke 5 5 false false (.split .spoke 2 6 false
    false (.hubcap (.one 1 2 (.one 3 3 (.one 4 4 (.one 7 4 (.one 8 4 (.two 0 2 7 (.two 5 6 6
    .nil)))))))) (.split .hat 2 5 true false .reducible (.split .hat 0 6 true false .reducible
    (.split .spoke 6 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 4 (.one 3 4 (.one 4 4 (.one
    5 2 (.one 6 3 (.one 7 4 (.one 8 4 .nil)))))))))) (.split .hat 6 5 true false .reducible (.split
    .hat 2 6 true false (.hubcap (.one 0 3 (.one 1 2 (.one 2 4 (.one 3 3 (.one 4 4 (.one 7 4 (.one
    8 4 (.two 5 6 6 .nil))))))))) (.split .hat 3 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2
    3 (.one 3 3 (.one 4 4 (.one 5 3 (.one 6 4 (.one 7 4 (.one 8 4 .nil)))))))))) (.split .fan1 2 5
    true false .reducible (.split .hat 4 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 3 (.one
    3 3 (.one 4 3 (.one 5 3 (.one 6 4 (.one 7 4 (.one 8 4 .nil)))))))))) (.split .fan1 4 5 true
    false .reducible (.split .hat 5 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 4 (.one 3 4
    (.one 4 3 (.one 5 3 (.one 6 3 (.one 7 4 (.one 8 4 .nil)))))))))) (.hubcap (.one 0 3 (.one 1 2
    (.one 2 4 (.one 3 4 (.one 4 4 (.one 7 4 (.one 8 4 (.two 5 6 5 .nil)))))))))))))))))))) (.split
    .spoke 6 6 true false (.similar 1 2 true) (.split .hat 6 5 false false (.similar 0 2 true)
    (.split .hat 5 5 true false .reducible (.split .hat 7 6 true false .reducible (.hubcap (.one 1
    2 (.one 3 4 (.one 4 4 (.one 5 2 (.one 6 3 (.one 7 4 (.one 8 4 (.two 0 2 7 .nil)))))))))))))))

theorem hole355_ok :
    checkScript theRedpart theDruleFork [] c2holes goal355.1 goal355.2.1 goal355.2.2 hole355 =
      true := by
  decide +kernel

/-- Goal of hole 356 of the hub size 9 presentation. -/
def goal356 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr77 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 356 of the hub size 9 presentation. -/
def hole356 : Script :=
  (.hubcap (.one 2 5 (.one 3 4 (.one 8 3 (.two 0 1 6 (.two 4 5 6 (.two 6 7 6 .nil)))))))

theorem hole356_ok :
    checkScript theRedpart theDruleFork [] c2holes goal356.1 goal356.2.1 goal356.2.2 hole356 =
      true := by
  decide +kernel

/-- Goal of hole 357 of the hub size 9 presentation. -/
def goal357 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr56 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 357 of the hub size 9 presentation. -/
def hole357 : Script :=
  (.hubcap (.one 2 5 (.one 4 5 (.one 5 3 (.one 7 3 (.one 8 3 (.two 0 1 6 (.two 3 6 5 .nil))))))))

theorem hole357_ok :
    checkScript theRedpart theDruleFork [] c2holes goal357.1 goal357.2.1 goal357.2.2 hole357 =
      true := by
  decide +kernel

/-- Goal of hole 358 of the hub size 9 presentation. -/
def goal358 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 358 of the hub size 9 presentation. -/
def hole358 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 2 (.one 7 4 (.one 8 3 (.two 3 6 7 (.two 4 5 8 .nil))))))))

theorem hole358_ok :
    checkScript theRedpart theDruleFork [] c2holes goal358.1 goal358.2.1 goal358.2.2 hole358 =
      true := by
  decide +kernel

/-- Goal of hole 359 of the hub size 9 presentation. -/
def goal359 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 359 of the hub size 9 presentation. -/
def hole359 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 4 (.one 7 4 (.one 8 3 (.two 3 6 7 (.two 4 5 8 .nil))))))))

theorem hole359_ok :
    checkScript theRedpart theDruleFork [] c2holes goal359.1 goal359.2.1 goal359.2.2 hole359 =
      true := by
  decide +kernel

/-- Goal of hole 360 of the hub size 9 presentation. -/
def goal360 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr56 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 360 of the hub size 9 presentation. -/
def hole360 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 4 (.one 3 2 (.one 6 5 (.one 7
    4 (.one 8 3 (.two 4 5 6 .nil))))))))) (.split .spoke 5 5 false false (.hubcap (.one 0 4 (.one 1
    2 (.one 2 4 (.one 3 3 (.one 4 4 (.one 7 3 (.one 8 3 (.two 5 6 6 .nil))))))))) (.hubcap (.one 1
    2 (.one 2 4 (.one 8 3 (.two 0 6 7 (.two 3 5 6 (.two 4 7 8 .nil)))))))))

theorem hole360_ok :
    checkScript theRedpart theDruleFork [] c2holes goal360.1 goal360.2.1 goal360.2.2 hole360 =
      true := by
  decide +kernel

/-- The goals of the holes of part 9. -/
def part9Holes : List ScriptGoal :=
  [goal325, goal326, goal327, goal328, goal329, goal330, goal331, goal332, goal333, goal334,
    goal335, goal336, goal337, goal338, goal339, goal340, goal341, goal342, goal343, goal344,
    goal345, goal346, goal347, goal348, goal349, goal350, goal351, goal352, goal353, goal354,
    goal355, goal356, goal357, goal358, goal359, goal360]

theorem part9Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part9Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole325_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole326_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole327_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole328_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole329_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole330_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole331_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole332_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole333_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole334_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole335_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole336_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole337_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole338_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole339_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole340_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole341_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole342_ok, ?_⟩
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present9
