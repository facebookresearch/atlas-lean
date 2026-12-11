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
# Presentation for hub size 7, part 9

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 313 of the hub size 7 presentation. -/
def goal313 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons .pr89 .pr59 (.cons .pr55 .pr55 (.cons6 .pr69
    .pr55 (.cons .pr77 .pr56 (.cons .pr66 .pr59 (.cons .pr77 .pr56 .nil))))))), (.cons .pr55 .pr55
    (.cons .pr89 .pr59 (.cons .pr55 .pr55 (.cons6 .pr69 .pr55 (.cons .pr77 .pr56 (.cons .pr66 .pr59
    (.cons .pr77 .pr56 .nil))))))))

/-- Hole 313 of the hub size 7 presentation. -/
def hole313 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 0 (.two 1 6 4 .nil)))))))

theorem hole313_ok :
    checkScript theRedpart theDruleFork [] c2holes goal313.1 goal313.2.1 goal313.2.2 hole313 =
      true := by
  decide +kernel

/-- Goal of hole 314 of the hub size 7 presentation. -/
def goal314 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons .pr89 .pr59 (.cons .pr55 .pr55 (.cons6 .pr69
    .pr69 (.cons7 .pr56 .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr56 .nil))))))), (.cons .pr55
    .pr55 (.cons .pr89 .pr59 (.cons .pr55 .pr55 (.cons6 .pr69 .pr69 (.cons7 .pr56 .pr79 .pr59
    (.cons .pr66 .pr59 (.cons .pr77 .pr56 .nil))))))))

/-- Hole 314 of the hub size 7 presentation. -/
def hole314 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 2 (.one 4 0 (.one 5 0 (.two 1 6 4 .nil)))))))

theorem hole314_ok :
    checkScript theRedpart theDruleFork [] c2holes goal314.1 goal314.2.1 goal314.2.2 hole314 =
      true := by
  decide +kernel

/-- Goal of hole 315 of the hub size 7 presentation. -/
def goal315 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons
    .pr89 .pr59 (.cons .pr55 .pr55 (.cons6 .pr69 .pr69 (.cons7 .pr56 .pr56 .pr59 (.cons .pr66 .pr59
    (.cons .pr77 .pr56 .nil))))))))

/-- Hole 315 of the hub size 7 presentation. -/
def hole315 : Script :=
  (.split .fan1 6 5 false false (.hubcap (.one 0 2 (.one 2 2 (.one 5 0 (.two 1 6 3 (.two 3 4 3
    .nil)))))) (.split .fan2 6 6 true false .reducible (.split .hat 4 5 true false (.hubcap (.one 0
    2 (.one 2 2 (.one 5 0 (.one 6 2 (.two 1 3 3 (.two 1 4 3 (.two 3 4 3 .nil)))))))) (.split .hat 3
    6 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 0 (.two 1 6 4
    .nil))))))) (.split .spoke 1 8 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 2
    (.one 5 0 (.two 4 6 4 .nil))))))) (.split .hat 1 5 true false .reducible (.split .hat 1 6 false
    false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 2 (.one 5 0 (.two 4 6 4 .nil)))))))
    (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 2 (.one 4 1 (.one 5 0 (.one 6 2
    .nil)))))))))))))))

theorem hole315_ok :
    checkScript theRedpart theDruleFork [] c2holes goal315.1 goal315.2.1 goal315.2.2 hole315 =
      true := by
  decide +kernel

/-- Goal of hole 316 of the hub size 7 presentation. -/
def goal316 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr79 .pr59 (.cons .pr99 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 316 of the hub size 7 presentation. -/
def hole316 : Script :=
  (.hubcap (.one 0 3 (.one 2 2 (.one 5 (-1) (.two 1 3 2 (.two 4 6 4 .nil))))))

theorem hole316_ok :
    checkScript theRedpart theDruleFork [] c2holes goal316.1 goal316.2.1 goal316.2.2 hole316 =
      true := by
  decide +kernel

/-- Goal of hole 317 of the hub size 7 presentation. -/
def goal317 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 317 of the hub size 7 presentation. -/
def hole317 : Script :=
  (.hubcap (.one 0 3 (.one 2 2 (.one 4 (-2) (.two 1 3 2 (.two 5 6 5 .nil))))))

theorem hole317_ok :
    checkScript theRedpart theDruleFork [] c2holes goal317.1 goal317.2.1 goal317.2.2 hole317 =
      true := by
  decide +kernel

/-- Goal of hole 318 of the hub size 7 presentation. -/
def goal318 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 318 of the hub size 7 presentation. -/
def hole318 : Script :=
  (.split .hat 4 5 true false .reducible (.split .hat 2 5 false false (.hubcap (.one 1 0 (.one 2 2
    (.one 3 1 (.two 0 4 2 (.two 5 6 5 .nil)))))) (.split .hat 3 6 false false (.hubcap (.one 2 2
    (.one 3 1 (.two 0 1 3 (.two 4 5 1 (.two 4 6 3 (.two 5 6 5 .nil))))))) (.split .fan1 3 5 true
    false .reducible (.split .hat 5 5 false false (.hubcap (.one 1 0 (.one 2 2 (.one 3 2 (.two 0 4
    1 (.two 5 6 5 .nil)))))) (.split .fan2 4 5 true false .reducible (.split .spoke 1 8 true false
    (.hubcap (.one 1 0 (.one 2 2 (.one 3 2 (.two 0 4 2 (.two 5 6 4 .nil)))))) (.split .hat 1 5
    false false (.hubcap (.one 1 0 (.one 2 2 (.one 3 2 (.two 0 4 2 (.two 5 6 4 .nil)))))) (.split
    .hat 6 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 3 2 (.one 4 0 (.one 5 0 (.one
    6 3 .nil)))))))) (.split .hat 0 5 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 2
    (.one 4 0 (.two 5 6 4 .nil))))))) (.hubcap (.one 0 3 (.one 1 (-1) (.one 2 2 (.one 3 2 (.one 4
    (-1) (.two 5 6 5 .nil)))))))))))))))))

theorem hole318_ok :
    checkScript theRedpart theDruleFork [] c2holes goal318.1 goal318.2.1 goal318.2.2 hole318 =
      true := by
  decide +kernel

/-- Goal of hole 319 of the hub size 7 presentation. -/
def goal319 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr79 .pr59 (.cons .pr78 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 319 of the hub size 7 presentation. -/
def hole319 : Script :=
  (.split .hat 0 5 true false (.similar 0 4 true) (.hubcap (.one 0 2 (.one 2 2 (.two 1 3 2 (.two 1
    6 2 (.two 3 4 3 (.two 4 5 3 (.two 5 6 3 .nil)))))))))

theorem hole319_ok :
    checkScript theRedpart theDruleFork [] c2holes goal319.1 goal319.2.1 goal319.2.2 hole319 =
      true := by
  decide +kernel

/-- Goal of hole 320 of the hub size 7 presentation. -/
def goal320 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons
    .pr67 .pr59 .nil))))))))

/-- Hole 320 of the hub size 7 presentation. -/
def hole320 : Script :=
  (.split .spoke 6 6 false false (.similar 1 4 true) (.split .hat 0 5 true false (.similar 0 4
    true) (.split .spoke 4 7 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 4 0 (.one 6 1
    (.two 1 5 4 .nil))))))) (.split .spoke 5 7 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 1
    (.one 5 0 (.one 6 1 (.two 1 4 4 .nil))))))) (.split .hat 1 5 true false (.hubcap (.one 0 2
    (.one 2 2 (.one 3 1 (.one 5 0 (.one 6 1 (.two 1 4 4 .nil))))))) (.split .hat 2 5 false false
    (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 1 (.one 6 1 (.two 4 5 3 .nil))))))) (.hubcap
    (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 1 (.one 6 1 .nil))))))))))))))

theorem hole320_ok :
    checkScript theRedpart theDruleFork [] c2holes goal320.1 goal320.2.1 goal320.2.2 hole320 =
      true := by
  decide +kernel

/-- Goal of hole 321 of the hub size 7 presentation. -/
def goal321 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 321 of the hub size 7 presentation. -/
def hole321 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 4 (-1) (.one 5 0 (.two 1 6 5 .nil)))))))

theorem hole321_ok :
    checkScript theRedpart theDruleFork [] c2holes goal321.1 goal321.2.1 goal321.2.2 hole321 =
      true := by
  decide +kernel

/-- Goal of hole 322 of the hub size 7 presentation. -/
def goal322 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 322 of the hub size 7 presentation. -/
def hole322 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 5 0 (.one 6 1 (.two 1 4 4 .nil)))))))

theorem hole322_ok :
    checkScript theRedpart theDruleFork [] c2holes goal322.1 goal322.2.1 goal322.2.2 hole322 =
      true := by
  decide +kernel

/-- Goal of hole 323 of the hub size 7 presentation. -/
def goal323 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr69 (.cons .pr55 .pr55 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 323 of the hub size 7 presentation. -/
def hole323 : Script :=
  (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 0 (.one 6 2 .nil))))))))

theorem hole323_ok :
    checkScript theRedpart theDruleFork [] c2holes goal323.1 goal323.2.1 goal323.2.2 hole323 =
      true := by
  decide +kernel

/-- Goal of hole 324 of the hub size 7 presentation. -/
def goal324 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr56 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr66 (.cons .pr55 .pr69 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 324 of the hub size 7 presentation. -/
def hole324 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 5 0 (.two 1 4 3 (.two 1 6 4 (.two 4 6 4 .nil))))))))

theorem hole324_ok :
    checkScript theRedpart theDruleFork [] c2holes goal324.1 goal324.2.1 goal324.2.2 hole324 =
      true := by
  decide +kernel

/-- Goal of hole 325 of the hub size 7 presentation. -/
def goal325 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr79 (.cons .pr55 .pr69 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 325 of the hub size 7 presentation. -/
def hole325 : Script :=
  (.split .hat 2 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 1 (.one 5 0 (.two 4 6
    5 .nil))))))) (.split .hat 4 5 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 4 1
    (.one 5 0 (.two 1 6 4 .nil))))))) (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 4 2 (.one 5 0
    (.two 1 6 3 .nil)))))))))

theorem hole325_ok :
    checkScript theRedpart theDruleFork [] c2holes goal325.1 goal325.2.1 goal325.2.2 hole325 =
      true := by
  decide +kernel

/-- Goal of hole 326 of the hub size 7 presentation. -/
def goal326 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 326 of the hub size 7 presentation. -/
def hole326 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.two 1 4 3 (.two 5 6 2 .nil))))))

theorem hole326_ok :
    checkScript theRedpart theDruleFork [] c2holes goal326.1 goal326.2.1 goal326.2.2 hole326 =
      true := by
  decide +kernel

/-- Goal of hole 327 of the hub size 7 presentation. -/
def goal327 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 327 of the hub size 7 presentation. -/
def hole327 : Script :=
  (.split .hat 2 5 false false (.hubcap (.one 2 2 (.one 3 1 (.two 0 1 3 (.two 4 5 1 (.two 4 6 3
    (.two 5 6 5 .nil))))))) (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 1 (.one 4 (-1) (.two 5 6
    3 .nil))))))))

theorem hole327_ok :
    checkScript theRedpart theDruleFork [] c2holes goal327.1 goal327.2.1 goal327.2.2 hole327 =
      true := by
  decide +kernel

/-- Goal of hole 328 of the hub size 7 presentation. -/
def goal328 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 328 of the hub size 7 presentation. -/
def hole328 : Script :=
  (.similar 0 4 true)

theorem hole328_ok :
    checkScript theRedpart theDruleFork [] c2holes goal328.1 goal328.2.1 goal328.2.2 hole328 =
      true := by
  decide +kernel

/-- Goal of hole 329 of the hub size 7 presentation. -/
def goal329 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr99
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 329 of the hub size 7 presentation. -/
def hole329 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 5 2 (.two 3 6 2 .nil)))))))

theorem hole329_ok :
    checkScript theRedpart theDruleFork [] c2holes goal329.1 goal329.2.1 goal329.2.2 hole329 =
      true := by
  decide +kernel

/-- Goal of hole 330 of the hub size 7 presentation. -/
def goal330 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 330 of the hub size 7 presentation. -/
def hole330 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 0 (.two 4 5 3 (.two 4 6 3 (.two 5 6 3 .nil))))))))

theorem hole330_ok :
    checkScript theRedpart theDruleFork [] c2holes goal330.1 goal330.2.1 goal330.2.2 hole330 =
      true := by
  decide +kernel

/-- Goal of hole 331 of the hub size 7 presentation. -/
def goal331 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 331 of the hub size 7 presentation. -/
def hole331 : Script :=
  (.split .spoke 3 6 true false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 5 1 (.one 6 0 (.two 3
    4 3 .nil))))))) (.split .hat 4 5 true false .reducible (.split .spoke 6 6 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 2 (.two 3 4 2 (.two 5 6 2 .nil)))))) (.hubcap (.one 0 2 (.one 1 2
    (.one 2 2 (.one 3 0 (.one 4 1 (.two 5 6 3 .nil))))))))))

theorem hole331_ok :
    checkScript theRedpart theDruleFork [] c2holes goal331.1 goal331.2.1 goal331.2.2 hole331 =
      true := by
  decide +kernel

/-- Goal of hole 332 of the hub size 7 presentation. -/
def goal332 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr56
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 332 of the hub size 7 presentation. -/
def hole332 : Script :=
  .reducible

theorem hole332_ok :
    checkScript theRedpart theDruleFork [] c2holes goal332.1 goal332.2.1 goal332.2.2 hole332 =
      true := by
  decide +kernel

/-- Goal of hole 333 of the hub size 7 presentation. -/
def goal333 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 333 of the hub size 7 presentation. -/
def hole333 : Script :=
  (.split .spoke 6 7 false false (.split .spoke 1 8 false false (.hubcap (.one 0 2 (.one 1 0 (.one
    2 3 (.one 3 3 (.one 4 2 (.one 5 0 (.one 6 0 .nil)))))))) (.split .hat 1 5 false false (.hubcap
    (.one 0 2 (.one 3 3 (.one 4 2 (.one 5 0 (.one 6 0 (.two 1 2 3 .nil))))))) (.hubcap (.one 0 2
    (.one 5 0 (.one 6 0 (.two 1 2 4 (.two 3 4 4 .nil)))))))) (.split .hat 6 5 true false .reducible
    (.split .hat 0 5 true false .reducible (.split .hat 1 5 true false (.hubcap (.one 0 2 (.one 3 3
    (.one 5 0 (.two 1 2 3 (.two 4 6 2 .nil)))))) (.split .hat 2 5 false false (.hubcap (.one 0 2
    (.one 1 0 (.one 2 3 (.one 5 0 (.one 6 1 (.two 3 4 4 .nil))))))) (.split .hat 3 5 false false
    (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 2 (.one 4 1 (.one 5 0 (.one 6 1 .nil))))))))
    (.hubcap (.one 0 2 (.one 1 (-1) (.one 2 3 (.one 3 3 (.one 4 2 (.one 5 0 (.one 6 1
    .nil))))))))))))))

theorem hole333_ok :
    checkScript theRedpart theDruleFork [] c2holes goal333.1 goal333.2.1 goal333.2.2 hole333 =
      true := by
  decide +kernel

/-- Goal of hole 334 of the hub size 7 presentation. -/
def goal334 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 334 of the hub size 7 presentation. -/
def hole334 : Script :=
  (.split .hat 1 5 true false (.hubcap (.one 0 2 (.one 1 4 (.one 2 2 (.one 5 0 (.one 6 0 (.two 3 4
    2 .nil))))))) (.split .hat 2 6 true false (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 5 0
    (.one 6 1 (.two 3 4 2 .nil))))))) (.split .spoke 6 7 false false (.hubcap (.one 0 2 (.one 5 0
    (.one 6 0 (.two 1 2 4 (.two 3 4 4 .nil)))))) (.hubcap (.one 0 2 (.one 5 0 (.one 6 1 (.two 1 2 3
    (.two 3 4 4 .nil)))))))))

theorem hole334_ok :
    checkScript theRedpart theDruleFork [] c2holes goal334.1 goal334.2.1 goal334.2.2 hole334 =
      true := by
  decide +kernel

/-- Goal of hole 335 of the hub size 7 presentation. -/
def goal335 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons
    .pr89 .pr59 .nil))))))))

/-- Hole 335 of the hub size 7 presentation. -/
def hole335 : Script :=
  (.split .spoke 1 7 false false (.hubcap (.one 0 2 (.one 2 2 (.one 6 0 (.two 1 3 4 (.two 4 5 2
    .nil)))))) (.split .spoke 3 7 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2 2 (.one 3 0
    (.one 6 0 (.two 4 5 2 .nil))))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 2 2
    (.one 6 0 (.two 1 3 4 (.two 4 5 2 .nil)))))) (.split .hat 3 5 false false (.hubcap (.one 0 2
    (.one 2 2 (.one 6 0 (.two 1 3 4 (.two 4 5 2 .nil)))))) (.hubcap (.one 0 2 (.one 2 2 (.one 6 0
    (.two 1 3 5 (.two 4 5 1 .nil))))))))))

theorem hole335_ok :
    checkScript theRedpart theDruleFork [] c2holes goal335.1 goal335.2.1 goal335.2.2 hole335 =
      true := by
  decide +kernel

/-- Goal of hole 336 of the hub size 7 presentation. -/
def goal336 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 .nil))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 336 of the hub size 7 presentation. -/
def hole336 : Script :=
  (.hubcap (.one 2 2 (.one 3 0 (.one 4 0 (.two 0 1 3 (.two 5 6 5 .nil))))))

theorem hole336_ok :
    checkScript theRedpart theDruleFork [] c2holes goal336.1 goal336.2.1 goal336.2.2 hole336 =
      true := by
  decide +kernel

/-- Goal of hole 337 of the hub size 7 presentation. -/
def goal337 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 .nil))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 337 of the hub size 7 presentation. -/
def hole337 : Script :=
  (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 4 0 (.one 5 0 (.two 3
    6 5 .nil))))))) (.split .hat 3 5 true false .reducible (.split .hat 2 5 true false (.hubcap
    (.one 2 2 (.one 3 0 (.one 4 0 (.two 0 1 3 (.two 5 6 5 .nil)))))) (.split .hat 3 6 false false
    (.hubcap (.one 2 2 (.one 3 0 (.one 4 0 (.two 0 1 3 (.two 5 6 5 .nil)))))) (.split .hat 0 5
    false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 1 (.one 4 0 (.two 5 6 4 .nil)))))))
    (.hubcap (.one 0 3 (.one 1 (-1) (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 1 (.one 6 4
    .nil)))))))))))))

theorem hole337_ok :
    checkScript theRedpart theDruleFork [] c2holes goal337.1 goal337.2.1 goal337.2.2 hole337 =
      true := by
  decide +kernel

/-- Goal of hole 338 of the hub size 7 presentation. -/
def goal338 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr67 .pr69 .nil))))))))

/-- Hole 338 of the hub size 7 presentation. -/
def hole338 : Script :=
  (.similar 0 4 true)

theorem hole338_ok :
    checkScript theRedpart theDruleFork [] c2holes goal338.1 goal338.2.1 goal338.2.2 hole338 =
      true := by
  decide +kernel

/-- Goal of hole 339 of the hub size 7 presentation. -/
def goal339 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr56 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr66 .pr69 .nil))))))))

/-- Hole 339 of the hub size 7 presentation. -/
def hole339 : Script :=
  (.similar 1 4 true)

theorem hole339_ok :
    checkScript theRedpart theDruleFork [] c2holes goal339.1 goal339.2.1 goal339.2.2 hole339 =
      true := by
  decide +kernel

/-- Goal of hole 340 of the hub size 7 presentation. -/
def goal340 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons
    .pr77 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr77 .pr69 .nil))))))))

/-- Hole 340 of the hub size 7 presentation. -/
def hole340 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.two 3 4 3 (.two 5 6 3 .nil))))))

theorem hole340_ok :
    checkScript theRedpart theDruleFork [] c2holes goal340.1 goal340.2.1 goal340.2.2 hole340 =
      true := by
  decide +kernel

/-- Goal of hole 341 of the hub size 7 presentation. -/
def goal341 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons7 .pr55 .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr66
    .pr69 (.cons .pr77 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons7 .pr55 .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr77 .pr69 .nil))))))))

/-- Hole 341 of the hub size 7 presentation. -/
def hole341 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.two 1 6 3 (.two 3 5 3 .nil))))))

theorem hole341_ok :
    checkScript theRedpart theDruleFork [] c2holes goal341.1 goal341.2.1 goal341.2.2 hole341 =
      true := by
  decide +kernel

/-- Goal of hole 342 of the hub size 7 presentation. -/
def goal342 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons7 .pr59 .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr66
    .pr69 (.cons .pr77 .pr69 .nil))))))), (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons7 .pr69 .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr66 .pr69 (.cons .pr77 .pr69 .nil))))))))

/-- Hole 342 of the hub size 7 presentation. -/
def hole342 : Script :=
  (.split .spoke 1 7 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.two 1 5 2 (.two 4 6 3
    .nil)))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 2 2 (.two 1 3 3 (.two 4 5 1
    (.two 4 6 3 (.two 5 6 3 .nil))))))) (.hubcap (.one 0 2 (.one 2 2 (.one 4 1 (.two 1 3 4 (.two 5
    6 1 .nil))))))))

theorem hole342_ok :
    checkScript theRedpart theDruleFork [] c2holes goal342.1 goal342.2.1 goal342.2.2 hole342 =
      true := by
  decide +kernel

/-- The goals of the holes of part 9. -/
def part9Holes : List ScriptGoal :=
  [goal313, goal314, goal315, goal316, goal317, goal318, goal319, goal320, goal321, goal322,
    goal323, goal324, goal325, goal326, goal327, goal328, goal329, goal330, goal331, goal332,
    goal333, goal334, goal335, goal336, goal337, goal338, goal339, goal340, goal341, goal342]

theorem part9Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part9Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole313_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole314_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole315_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole316_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole317_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole318_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole319_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole320_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole321_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole322_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole323_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole324_ok, ?_⟩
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
