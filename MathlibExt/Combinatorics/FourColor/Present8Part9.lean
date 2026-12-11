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
# Presentation for hub size 8, part 9

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the presentation script for hub size 8, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Goal of hole 325 of the hub size 8 presentation. -/
def goal325 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr88 .pr69 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons6 .pr59 .pr69 (.cons .pr55 .pr56
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 325 of the hub size 8 presentation. -/
def hole325 : Script :=
  (.split .spoke 5 7 false false (.hubcap (.one 0 1 (.one 1 2 (.two 2 3 7 (.two 4 6 6 (.two 5 7 4
    .nil)))))) (.split .hat 5 5 true false .reducible (.split .hat 6 5 true false .reducible
    (.split .hat 1 5 false false (.hubcap (.one 0 0 (.one 1 2 (.one 2 3 (.one 7 4 (.two 3 5 5 (.two
    4 6 6 .nil))))))) (.split .hat 2 6 false false (.hubcap (.one 0 1 (.one 1 2 (.two 2 5 4 (.two 3
    6 7 (.two 4 7 6 .nil)))))) (.hubcap (.one 0 0 (.one 1 2 (.one 2 4 (.one 7 4 (.two 3 5 4 (.two 4
    6 6 .nil))))))))))))

theorem hole325_ok :
    checkScript theRedpart theDruleFork [] c2holes goal325.1 goal325.2.1 goal325.2.2 hole325 =
      true := by
  decide +kernel

/-- Goal of hole 326 of the hub size 8 presentation. -/
def goal326 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons6 .pr59 .pr69 (.cons .pr55 .pr56
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 326 of the hub size 8 presentation. -/
def hole326 : Script :=
  (.hubcap (.one 1 2 (.one 5 0 (.two 0 3 6 (.two 2 6 6 (.two 4 7 6 .nil))))))

theorem hole326_ok :
    checkScript theRedpart theDruleFork [] c2holes goal326.1 goal326.2.1 goal326.2.2 hole326 =
      true := by
  decide +kernel

/-- Goal of hole 327 of the hub size 8 presentation. -/
def goal327 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr77 .pr69 (.cons .pr55 .pr69 (.cons .pr66 .pr69 (.cons6 .pr59 .pr69 (.cons .pr55 .pr56
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 327 of the hub size 8 presentation. -/
def hole327 : Script :=
  (.hubcap (.one 1 2 (.two 3 6 7 (.two 4 7 6 (.two 0 2 4 (.two 0 5 3 (.two 2 5 4 .nil)))))))

theorem hole327_ok :
    checkScript theRedpart theDruleFork [] c2holes goal327.1 goal327.2.1 goal327.2.2 hole327 =
      true := by
  decide +kernel

/-- Goal of hole 328 of the hub size 8 presentation. -/
def goal328 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr77 .pr69 (.cons .pr55 .pr55 (.cons .pr66 .pr69 (.cons6 .pr59 .pr69 (.cons .pr55 .pr56
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 328 of the hub size 8 presentation. -/
def hole328 : Script :=
  (.split .hat 2 6 true false .reducible (.split .hat 3 5 true false .reducible (.split .fan2 0 5
    true false .reducible (.split .hat 4 5 false false (.similar 0 2 true) (.split .hat 7 5 true
    false .reducible (.split .spoke 5 7 true false (.hubcap (.one 0 3 (.one 1 2 (.one 4 3 (.one 5 1
    (.one 6 3 (.one 7 3 (.two 2 3 5 .nil)))))))) (.split .hat 3 6 false false (.hubcap (.one 0 3
    (.one 1 2 (.one 2 1 (.one 3 3 (.one 4 3 (.one 5 1 (.one 6 3 (.one 7 3 .nil))))))))) (.split
    .hat 5 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 4 3 (.one 5 1 (.one 6 3 (.one 7 3 (.two
    2 3 5 .nil)))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 3 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6
    3 (.one 7 3 .nil)))))))))))))))))

theorem hole328_ok :
    checkScript theRedpart theDruleFork [] c2holes goal328.1 goal328.2.1 goal328.2.2 hole328 =
      true := by
  decide +kernel

/-- Goal of hole 329 of the hub size 8 presentation. -/
def goal329 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 329 of the hub size 8 presentation. -/
def hole329 : Script :=
  (.split .hat 4 5 false false (.similar 0 2 true) (.split .hat 7 5 true false .reducible (.split
    .fan1 2 5 true false .reducible (.split .fan1 3 5 true false .reducible (.split .hat 3 6 false
    false (.hubcap (.one 0 1 (.one 1 3 (.one 2 3 (.one 3 3 (.one 4 3 (.one 5 1 (.one 6 3 (.one 7 3
    .nil))))))))) (.split .hat 3 5 true false (.hubcap (.one 1 3 (.one 4 3 (.one 6 3 (.one 7 3
    (.two 0 2 4 (.two 3 5 4 .nil))))))) (.split .spoke 5 8 false false (.hubcap (.one 0 1 (.one 1 3
    (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3 (.two 2 3 7 .nil)))))))) (.split .spoke 0 8 false false
    (.hubcap (.one 0 0 (.one 1 3 (.one 4 3 (.one 5 1 (.one 6 3 (.one 7 3 (.two 2 3 7 .nil))))))))
    (.split .hat 1 5 true false (.hubcap (.one 0 0 (.one 1 3 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5
    1 (.one 6 3 (.one 7 3 .nil))))))))) (.split .spoke 5 7 true false (.hubcap (.one 0 1 (.one 1 3
    (.one 4 3 (.one 5 1 (.one 6 3 (.one 7 3 (.two 2 3 6 .nil)))))))) (.split .hat 5 5 false false
    (.hubcap (.one 0 1 (.one 1 3 (.one 4 3 (.one 5 1 (.one 6 3 (.one 7 3 (.two 2 3 6 .nil))))))))
    (.hubcap (.one 0 1 (.one 1 3 (.one 2 4 (.one 3 3 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 3
    .nil))))))))))))))))))))

theorem hole329_ok :
    checkScript theRedpart theDruleFork [] c2holes goal329.1 goal329.2.1 goal329.2.2 hole329 =
      true := by
  decide +kernel

/-- Goal of hole 330 of the hub size 8 presentation. -/
def goal330 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 330 of the hub size 8 presentation. -/
def hole330 : Script :=
  (.similar 0 2 true)

theorem hole330_ok :
    checkScript theRedpart theDruleFork [] c2holes goal330.1 goal330.2.1 goal330.2.2 hole330 =
      true := by
  decide +kernel

/-- Goal of hole 331 of the hub size 8 presentation. -/
def goal331 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 331 of the hub size 8 presentation. -/
def hole331 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 5 .nil)))))))

theorem hole331_ok :
    checkScript theRedpart theDruleFork [] c2holes goal331.1 goal331.2.1 goal331.2.2 hole331 =
      true := by
  decide +kernel

/-- Goal of hole 332 of the hub size 8 presentation. -/
def goal332 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 332 of the hub size 8 presentation. -/
def hole332 : Script :=
  (.hubcap (.one 2 0 (.one 3 2 (.one 6 4 (.one 7 4 (.two 0 1 5 (.two 4 5 5 .nil)))))))

theorem hole332_ok :
    checkScript theRedpart theDruleFork [] c2holes goal332.1 goal332.2.1 goal332.2.2 hole332 =
      true := by
  decide +kernel

/-- Goal of hole 333 of the hub size 8 presentation. -/
def goal333 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 333 of the hub size 8 presentation. -/
def hole333 : Script :=
  (.hubcap (.one 2 2 (.one 3 0 (.one 6 4 (.one 7 4 (.two 0 1 5 (.two 4 5 5 .nil)))))))

theorem hole333_ok :
    checkScript theRedpart theDruleFork [] c2holes goal333.1 goal333.2.1 goal333.2.2 hole333 =
      true := by
  decide +kernel

/-- Goal of hole 334 of the hub size 8 presentation. -/
def goal334 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 334 of the hub size 8 presentation. -/
def hole334 : Script :=
  (.hubcap (.one 4 0 (.one 5 3 (.one 6 4 (.one 7 4 (.two 0 1 5 (.two 2 3 4 .nil)))))))

theorem hole334_ok :
    checkScript theRedpart theDruleFork [] c2holes goal334.1 goal334.2.1 goal334.2.2 hole334 =
      true := by
  decide +kernel

/-- Goal of hole 335 of the hub size 8 presentation. -/
def goal335 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 335 of the hub size 8 presentation. -/
def hole335 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 5 .nil)))))))

theorem hole335_ok :
    checkScript theRedpart theDruleFork [] c2holes goal335.1 goal335.2.1 goal335.2.2 hole335 =
      true := by
  decide +kernel

/-- Goal of hole 336 of the hub size 8 presentation. -/
def goal336 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 336 of the hub size 8 presentation. -/
def hole336 : Script :=
  (.hubcap (.one 0 0 (.one 6 4 (.one 7 4 (.two 4 5 5 (.two 1 2 4 (.two 1 3 5 (.two 2 3 6
    .nil))))))))

theorem hole336_ok :
    checkScript theRedpart theDruleFork [] c2holes goal336.1 goal336.2.1 goal336.2.2 hole336 =
      true := by
  decide +kernel

/-- Goal of hole 337 of the hub size 8 presentation. -/
def goal337 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 337 of the hub size 8 presentation. -/
def hole337 : Script :=
  (.similar 0 2 true)

theorem hole337_ok :
    checkScript theRedpart theDruleFork [] c2holes goal337.1 goal337.2.1 goal337.2.2 hole337 =
      true := by
  decide +kernel

/-- Goal of hole 338 of the hub size 8 presentation. -/
def goal338 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr79 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 338 of the hub size 8 presentation. -/
def hole338 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 2 (.one 6 4 (.one 7 4 (.two 4 5 5 .nil))))))))

theorem hole338_ok :
    checkScript theRedpart theDruleFork [] c2holes goal338.1 goal338.2.1 goal338.2.2 hole338 =
      true := by
  decide +kernel

/-- Goal of hole 339 of the hub size 8 presentation. -/
def goal339 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr79 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr79 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 339 of the hub size 8 presentation. -/
def hole339 : Script :=
  (.hubcap (.one 0 1 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 5 .nil)))))))

theorem hole339_ok :
    checkScript theRedpart theDruleFork [] c2holes goal339.1 goal339.2.1 goal339.2.2 hole339 =
      true := by
  decide +kernel

/-- Goal of hole 340 of the hub size 8 presentation. -/
def goal340 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr56 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 340 of the hub size 8 presentation. -/
def hole340 : Script :=
  (.split .hat 7 6 true false .reducible (.split .spoke 0 6 false false (.hubcap (.one 6 4 (.one 7
    3 (.two 0 1 4 (.two 2 3 4 (.two 4 5 5 .nil)))))) (.split .fan1 0 5 true false .reducible
    (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 7 4 (.two 3 6 5
    (.two 4 5 5 .nil))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 0
    (.one 7 4 (.two 3 6 7 (.two 4 5 5 .nil))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 2
    (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 2 (.one 7 4 (.two 5 6 6 .nil)))))))) (.split .spoke 5 6
    false false (.hubcap (.one 0 2 (.one 1 2 (.one 6 3 (.one 7 4 (.two 2 3 4 (.two 4 5 5
    .nil))))))) (.hubcap (.one 0 2 (.one 1 2 (.one 3 2 (.one 5 4 (.one 6 4 (.one 7 4 (.two 2 4 2
    .nil)))))))))))))))

theorem hole340_ok :
    checkScript theRedpart theDruleFork [] c2holes goal340.1 goal340.2.1 goal340.2.2 hole340 =
      true := by
  decide +kernel

/-- Goal of hole 341 of the hub size 8 presentation. -/
def goal341 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil)))))))),
    (.cons .pr67 .pr56 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr69 .nil)))))))))

/-- Hole 341 of the hub size 8 presentation. -/
def hole341 : Script :=
  (.hubcap (.one 6 3 (.one 7 4 (.two 0 1 4 (.two 2 3 4 (.two 4 5 5 .nil))))))

theorem hole341_ok :
    checkScript theRedpart theDruleFork [] c2holes goal341.1 goal341.2.1 goal341.2.2 hole341 =
      true := by
  decide +kernel

/-- Goal of hole 342 of the hub size 8 presentation. -/
def goal342 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr67 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 342 of the hub size 8 presentation. -/
def hole342 : Script :=
  .reducible

theorem hole342_ok :
    checkScript theRedpart theDruleFork [] c2holes goal342.1 goal342.2.1 goal342.2.2 hole342 =
      true := by
  decide +kernel

/-- Goal of hole 343 of the hub size 8 presentation. -/
def goal343 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons .pr77 .pr66 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 343 of the hub size 8 presentation. -/
def hole343 : Script :=
  (.hubcap (.one 6 4 (.one 7 4 (.two 0 1 3 (.two 2 3 4 (.two 4 5 5 .nil))))))

theorem hole343_ok :
    checkScript theRedpart theDruleFork [] c2holes goal343.1 goal343.2.1 goal343.2.2 hole343 =
      true := by
  decide +kernel

/-- Goal of hole 344 of the hub size 8 presentation. -/
def goal344 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons6 .pr66 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil)))))))),
    (.cons6 .pr66 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 344 of the hub size 8 presentation. -/
def hole344 : Script :=
  .reducible

theorem hole344_ok :
    checkScript theRedpart theDruleFork [] c2holes goal344.1 goal344.2.1 goal344.2.2 hole344 =
      true := by
  decide +kernel

/-- Goal of hole 345 of the hub size 8 presentation. -/
def goal345 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons6 .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 345 of the hub size 8 presentation. -/
def hole345 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 0 (.one 4 2 (.one 5
    3 (.one 6 4 (.one 7 4 .nil))))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 2
    (.one 2 0 (.one 3 2 (.one 4 2 (.one 5 3 (.one 6 4 (.one 7 4 .nil))))))))) (.split .spoke 5 6
    false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 2 (.one 6 4 (.one 7 4 (.two 4 5 3
    .nil)))))))) (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 1 1 (.one 4 2 (.one 5 3
    (.one 6 4 (.one 7 4 (.two 2 3 3 .nil)))))))) (.split .hat 2 5 true false .reducible (.split
    .fan1 0 6 true false .reducible (.split .hat 3 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one
    4 2 (.one 5 3 (.one 6 4 (.one 7 4 (.two 2 3 2 .nil)))))))) (.split .fan1 3 5 true false
    .reducible (.split .hat 4 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 5 3 (.one
    6 4 (.one 7 4 (.two 3 4 3 .nil)))))))) (.split .hat 4 5 true false (.hubcap (.one 0 3 (.one 1 2
    (.one 2 1 (.one 3 2 (.one 4 1 (.one 5 3 (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 5 5
    false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 2 (.one 6 4 (.one 7 4 (.two 4 5 4
    .nil)))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 1 (.one 4 2 (.one 5 3 (.one 6 4
    (.one 7 4 .nil))))))))))))))))))))

theorem hole345_ok :
    checkScript theRedpart theDruleFork [] c2holes goal345.1 goal345.2.1 goal345.2.2 hole345 =
      true := by
  decide +kernel

/-- Goal of hole 346 of the hub size 8 presentation. -/
def goal346 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons6 .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr56 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 346 of the hub size 8 presentation. -/
def hole346 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 6 4 (.one 7 4 (.two 3 4 4 (.two 3 5 7 (.two 4 5 4
    .nil)))))))))

theorem hole346_ok :
    checkScript theRedpart theDruleFork [] c2holes goal346.1 goal346.2.1 goal346.2.2 hole346 =
      true := by
  decide +kernel

/-- Goal of hole 347 of the hub size 8 presentation. -/
def goal347 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil))))))))], (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))),
    (.cons6 .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil)))))))))

/-- Hole 347 of the hub size 8 presentation. -/
def hole347 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 4 2 (.one 6 4 (.one 7
    4 (.two 3 5 3 .nil)))))))) (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 1 1 (.one 6 4
    (.one 7 4 (.two 2 3 4 (.two 4 5 4 .nil))))))) (.split .hat 2 5 true false .reducible (.split
    .fan1 0 6 true false .reducible (.split .hat 3 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one
    6 4 (.one 7 4 (.two 2 3 3 (.two 4 5 4 .nil))))))) (.split .fan1 3 5 true false .reducible
    (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 3 (.one 6 4 (.one
    7 4 (.two 4 5 3 .nil)))))))) (.split .hat 5 5 true false .reducible (.split .hat 4 5 false
    false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 2 (.one 4 1 (.one 5 3 (.one 6 4 (.one 7 4
    .nil))))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 3 (.one 6 4 (.one 7 4 (.two 4 5 3
    .nil)))))))))))))))))

theorem hole347_ok :
    checkScript theRedpart theDruleFork [] c2holes goal347.1 goal347.2.1 goal347.2.2 hole347 =
      true := by
  decide +kernel

/-- Goal of hole 348 of the hub size 8 presentation. -/
def goal348 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr67 .pr59
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 348 of the hub size 8 presentation. -/
def hole348 : Script :=
  (.similar 0 2 true)

theorem hole348_ok :
    checkScript theRedpart theDruleFork [] c2holes goal348.1 goal348.2.1 goal348.2.2 hole348 =
      true := by
  decide +kernel

/-- Goal of hole 349 of the hub size 8 presentation. -/
def goal349 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr59 (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 349 of the hub size 8 presentation. -/
def hole349 : Script :=
  (.hubcap (.one 1 0 (.one 6 4 (.two 0 7 7 (.two 2 3 4 (.two 4 5 5 .nil))))))

theorem hole349_ok :
    checkScript theRedpart theDruleFork [] c2holes goal349.1 goal349.2.1 goal349.2.2 hole349 =
      true := by
  decide +kernel

/-- Goal of hole 350 of the hub size 8 presentation. -/
def goal350 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59
    (.cons .pr66 .pr79 (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 350 of the hub size 8 presentation. -/
def hole350 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 5 .nil)))))))

theorem hole350_ok :
    checkScript theRedpart theDruleFork [] c2holes goal350.1 goal350.2.1 goal350.2.2 hole350 =
      true := by
  decide +kernel

/-- Goal of hole 351 of the hub size 8 presentation. -/
def goal351 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr66 .pr59
    (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr79 (.cons .pr66 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 351 of the hub size 8 presentation. -/
def hole351 : Script :=
  (.hubcap (.one 2 0 (.one 3 2 (.one 6 4 (.one 7 4 (.two 0 1 5 (.two 4 5 5 .nil)))))))

theorem hole351_ok :
    checkScript theRedpart theDruleFork [] c2holes goal351.1 goal351.2.1 goal351.2.2 hole351 =
      true := by
  decide +kernel

/-- Goal of hole 352 of the hub size 8 presentation. -/
def goal352 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons6 .pr56 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr56 .pr55
    (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 352 of the hub size 8 presentation. -/
def hole352 : Script :=
  .reducible

theorem hole352_ok :
    checkScript theRedpart theDruleFork [] c2holes goal352.1 goal352.2.1 goal352.2.2 hole352 =
      true := by
  decide +kernel

/-- Goal of hole 353 of the hub size 8 presentation. -/
def goal353 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons6 .pr59 .pr55 (.cons6 .pr56 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66
    .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr79
    .pr55 (.cons6 .pr56 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr67
    .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 353 of the hub size 8 presentation. -/
def hole353 : Script :=
  .reducible

theorem hole353_ok :
    checkScript theRedpart theDruleFork [] c2holes goal353.1 goal353.2.1 goal353.2.2 hole353 =
      true := by
  decide +kernel

/-- Goal of hole 354 of the hub size 8 presentation. -/
def goal354 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons6 .pr59 .pr55 (.cons .pr66 .pr66 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr79 .pr55
    (.cons6 .pr66 .pr69 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 354 of the hub size 8 presentation. -/
def hole354 : Script :=
  (.hubcap (.one 0 1 (.one 1 1 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 5 .nil)))))))

theorem hole354_ok :
    checkScript theRedpart theDruleFork [] c2holes goal354.1 goal354.2.1 goal354.2.2 hole354 =
      true := by
  decide +kernel

/-- Goal of hole 355 of the hub size 8 presentation. -/
def goal355 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons6 .pr59 .pr55 (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr79 .pr55
    (.cons6 .pr55 .pr69 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 355 of the hub size 8 presentation. -/
def hole355 : Script :=
  (.split .hat 4 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 4 2 (.one 5 4 (.one 6 4 (.one 7 4
    (.two 2 3 2 .nil)))))))) (.split .hat 5 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2
    (.one 5 2 (.one 6 4 (.one 7 4 (.two 3 4 4 .nil)))))))) (.split .hat 6 6 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 4 .nil))))))) (.split .hat 6 5
    true false (.hubcap (.one 0 2 (.one 1 2 (.one 6 4 (.one 7 3 (.two 2 3 4 (.two 4 5 5 .nil)))))))
    (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 4
    (.two 4 5 4 .nil))))))) (.hubcap (.one 0 2 (.one 1 2 (.one 6 3 (.one 7 3 (.two 2 3 4 (.two 4 5
    5 .nil))))))))))))

theorem hole355_ok :
    checkScript theRedpart theDruleFork [] c2holes goal355.1 goal355.2.1 goal355.2.2 hole355 =
      true := by
  decide +kernel

/-- Goal of hole 356 of the hub size 8 presentation. -/
def goal356 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr79
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr59 .pr66
    (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr79 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 356 of the hub size 8 presentation. -/
def hole356 : Script :=
  (.hubcap (.one 6 4 (.one 7 4 (.two 0 1 4 (.two 2 3 3 (.two 4 5 5 .nil))))))

theorem hole356_ok :
    checkScript theRedpart theDruleFork [] c2holes goal356.1 goal356.2.1 goal356.2.2 hole356 =
      true := by
  decide +kernel

/-- Goal of hole 357 of the hub size 8 presentation. -/
def goal357 : ScriptGoal :=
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
    (.cons .pr67 .pr79 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr59 .pr66
    (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons .pr67 .pr79
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 357 of the hub size 8 presentation. -/
def hole357 : Script :=
  (.hubcap (.one 6 4 (.one 7 4 (.two 0 1 4 (.two 2 3 4 (.two 4 5 4 .nil))))))

theorem hole357_ok :
    checkScript theRedpart theDruleFork [] c2holes goal357.1 goal357.2.1 goal357.2.2 hole357 =
      true := by
  decide +kernel

/-- Goal of hole 358 of the hub size 8 presentation. -/
def goal358 : ScriptGoal :=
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
    (.cons .pr67 .pr59 (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr59 .pr66
    (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons .pr67 .pr56
    (.cons .pr55 .pr79 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 358 of the hub size 8 presentation. -/
def hole358 : Script :=
  (.hubcap (.one 0 3 (.one 7 4 (.two 1 6 5 (.two 2 3 4 (.two 4 5 4 .nil))))))

theorem hole358_ok :
    checkScript theRedpart theDruleFork [] c2holes goal358.1 goal358.2.1 goal358.2.2 hole358 =
      true := by
  decide +kernel

/-- Goal of hole 359 of the hub size 8 presentation. -/
def goal359 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr77 .pr56 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr59 .pr66
    (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr77 .pr56 (.cons .pr66 .pr56 (.cons .pr67 .pr56
    (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 359 of the hub size 8 presentation. -/
def hole359 : Script :=
  (.hubcap (.one 2 0 (.one 6 4 (.one 7 4 (.two 0 1 4 (.two 3 4 5 (.two 3 5 7 (.two 4 5 5
    .nil))))))))

theorem hole359_ok :
    checkScript theRedpart theDruleFork [] c2holes goal359.1 goal359.2.1 goal359.2.2 hole359 =
      true := by
  decide +kernel

/-- Goal of hole 360 of the hub size 8 presentation. -/
def goal360 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))],
    (.cons6 .pr59 .pr66 (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr67 .pr66 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons6 .pr59 .pr66
    (.cons .pr66 .pr56 (.cons .pr67 .pr79 (.cons .pr66 .pr66 (.cons .pr66 .pr56 (.cons .pr67 .pr56
    (.cons .pr55 .pr56 (.cons .pr55 .pr59 .nil)))))))))

/-- Hole 360 of the hub size 8 presentation. -/
def hole360 : Script :=
  (.hubcap (.one 6 4 (.one 7 4 (.two 0 1 4 (.two 2 3 3 (.two 4 5 5 .nil))))))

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

end MetaMathlibExt.FourColor.Present8
