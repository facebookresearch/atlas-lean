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
# Presentation for hub size 9, part 8

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): subtrees of the presentation script for hub size 9, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Goal of hole 294 of the hub size 9 presentation. -/
def goal294 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 294 of the hub size 9 presentation. -/
def hole294 : Script :=
  (.hubcap (.one 0 5 (.one 4 2 (.one 8 4 (.two 1 7 7 (.two 2 3 6 (.two 5 6 6 .nil)))))))

theorem hole294_ok :
    checkScript theRedpart theDruleFork [] c2holes goal294.1 goal294.2.1 goal294.2.2 hole294 =
      true := by
  decide +kernel

/-- Goal of hole 295 of the hub size 9 presentation. -/
def goal295 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 295 of the hub size 9 presentation. -/
def hole295 : Script :=
  (.hubcap (.one 0 5 (.one 1 4 (.one 2 4 (.one 3 4 (.one 4 4 (.one 5 2 (.one 6 0 (.one 7 3 (.one 8
    4 .nil))))))))))

theorem hole295_ok :
    checkScript theRedpart theDruleFork [] c2holes goal295.1 goal295.2.1 goal295.2.2 hole295 =
      true := by
  decide +kernel

/-- Goal of hole 296 of the hub size 9 presentation. -/
def goal296 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 296 of the hub size 9 presentation. -/
def hole296 : Script :=
  (.hubcap (.one 0 4 (.one 8 4 (.two 2 3 7 (.two 5 6 6 (.two 1 4 6 (.two 1 7 6 (.two 4 7 7
    .nil))))))))

theorem hole296_ok :
    checkScript theRedpart theDruleFork [] c2holes goal296.1 goal296.2.1 goal296.2.2 hole296 =
      true := by
  decide +kernel

/-- Goal of hole 297 of the hub size 9 presentation. -/
def goal297 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr59 .pr55 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons6 .pr59 .pr55 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 297 of the hub size 9 presentation. -/
def hole297 : Script :=
  .reducible

theorem hole297_ok :
    checkScript theRedpart theDruleFork [] c2holes goal297.1 goal297.2.1 goal297.2.2 hole297 =
      true := by
  decide +kernel

/-- Goal of hole 298 of the hub size 9 presentation. -/
def goal298 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons6 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr59
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 298 of the hub size 9 presentation. -/
def hole298 : Script :=
  (.hubcap (.one 0 5 (.one 8 4 (.two 1 7 7 (.two 5 6 6 (.two 2 3 7 (.two 2 4 5 (.two 3 4 5
    .nil))))))))

theorem hole298_ok :
    checkScript theRedpart theDruleFork [] c2holes goal298.1 goal298.2.1 goal298.2.2 hole298 =
      true := by
  decide +kernel

/-- Goal of hole 299 of the hub size 9 presentation. -/
def goal299 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons6 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 299 of the hub size 9 presentation. -/
def hole299 : Script :=
  (.hubcap (.one 0 5 (.one 7 3 (.one 8 4 (.two 1 3 6 (.two 2 4 7 (.two 5 6 5 .nil)))))))

theorem hole299_ok :
    checkScript theRedpart theDruleFork [] c2holes goal299.1 goal299.2.1 goal299.2.2 hole299 =
      true := by
  decide +kernel

/-- Goal of hole 300 of the hub size 9 presentation. -/
def goal300 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons6 .pr59 .pr69 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 300 of the hub size 9 presentation. -/
def hole300 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 4 (.one 7 4 (.one 8 4 (.two 3
    4 4 (.two 5 6 6 .nil)))))))) (.split .hat 2 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2
    3 (.one 3 3 (.one 4 3 (.one 7 4 (.one 8 4 (.two 5 6 6 .nil))))))))) (.split .fan1 2 5 true
    false .reducible (.split .hat 3 5 false false (.hubcap (.one 0 5 (.one 1 4 (.one 2 3 (.one 7 3
    (.one 8 4 (.two 3 4 6 (.two 5 6 5 .nil)))))))) (.hubcap (.one 0 5 (.one 1 4 (.one 2 4 (.one 7 3
    (.one 8 4 (.two 3 4 5 (.two 5 6 5 .nil))))))))))))

theorem hole300_ok :
    checkScript theRedpart theDruleFork [] c2holes goal300.1 goal300.2.1 goal300.2.2 hole300 =
      true := by
  decide +kernel

/-- Goal of hole 301 of the hub size 9 presentation. -/
def goal301 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 301 of the hub size 9 presentation. -/
def hole301 : Script :=
  (.split .spoke 6 6 true false .reducible (.split .spoke 2 7 false false (.hubcap (.one 0 5 (.one
    1 3 (.one 2 2 (.one 3 3 (.one 4 5 (.one 5 3 (.one 6 2 (.one 7 3 (.one 8 4 .nil))))))))))
    (.split .spoke 3 6 false false (.hubcap (.one 0 5 (.one 1 4 (.one 2 3 (.one 3 4 (.one 5 3 (.one
    7 3 (.one 8 4 (.two 4 6 4 .nil))))))))) (.split .spoke 3 5 true false (.hubcap (.one 0 5 (.one
    3 3 (.one 4 5 (.one 5 3 (.one 6 1 (.one 7 3 (.one 8 4 (.two 1 2 6 .nil))))))))) (.split .spoke
    2 6 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 4 (.one 3 2 (.one 4 4 (.one 5 3 (.one 6 2
    (.one 7 3 (.one 8 4 .nil)))))))))) (.split .spoke 6 7 false false (.split .hat 1 5 false false
    (.hubcap (.one 0 4 (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 4 (.one 5 3 (.one 6 1 (.one 7 3 (.one
    8 4 .nil)))))))))) (.split .fan1 0 5 true false .reducible (.split .hat 2 5 false false
    (.hubcap (.one 0 4 (.one 1 3 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 3 (.one 6 1 (.one 7 3 (.one
    8 4 .nil)))))))))) (.split .fan1 2 5 true false .reducible (.split .hat 3 5 false false
    (.hubcap (.one 0 5 (.one 1 4 (.one 2 3 (.one 5 3 (.one 6 1 (.one 7 3 (.one 8 4 (.two 3 4 7
    .nil))))))))) (.hubcap (.one 0 5 (.one 1 4 (.one 2 4 (.one 5 3 (.one 6 1 (.one 7 3 (.one 8 4
    (.two 3 4 6 .nil)))))))))))))) (.split .hat 6 5 true false .reducible (.split .hat 7 5 true
    false .reducible (.split .hat 1 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 4 (.one 5 3
    (.one 6 2 (.one 7 3 (.one 8 4 (.two 3 4 6 .nil))))))))) (.split .fan1 0 5 true false .reducible
    (.split .hat 2 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5
    3 (.one 6 2 (.one 7 3 (.one 8 4 .nil)))))))))) (.split .fan1 2 5 true false .reducible (.split
    .hat 3 5 false false (.hubcap (.one 0 5 (.one 1 4 (.one 2 3 (.one 5 3 (.one 6 2 (.one 7 3 (.one
    8 4 (.two 3 4 6 .nil))))))))) (.hubcap (.one 0 5 (.one 1 4 (.one 2 4 (.one 5 3 (.one 6 2 (.one
    7 3 (.one 8 4 (.two 3 4 5 .nil))))))))))))))))))))))

theorem hole301_ok :
    checkScript theRedpart theDruleFork [] c2holes goal301.1 goal301.2.1 goal301.2.2 hole301 =
      true := by
  decide +kernel

/-- Goal of hole 302 of the hub size 9 presentation. -/
def goal302 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr67 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 302 of the hub size 9 presentation. -/
def hole302 : Script :=
  .reducible

theorem hole302_ok :
    checkScript theRedpart theDruleFork [] c2holes goal302.1 goal302.2.1 goal302.2.2 hole302 =
      true := by
  decide +kernel

/-- Goal of hole 303 of the hub size 9 presentation. -/
def goal303 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr67 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 303 of the hub size 9 presentation. -/
def hole303 : Script :=
  .reducible

theorem hole303_ok :
    checkScript theRedpart theDruleFork [] c2holes goal303.1 goal303.2.1 goal303.2.2 hole303 =
      true := by
  decide +kernel

/-- Goal of hole 304 of the hub size 9 presentation. -/
def goal304 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr69 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr67 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 304 of the hub size 9 presentation. -/
def hole304 : Script :=
  (.hubcapCut (.one 5 3 (.one 6 0 (.one 7 4 (.one 8 4 (.two 0 1 8 (.two 0 2 8 (.two 1 4 8 (.two 2 3
    7 (.two 3 4 8 .nil))))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf])

theorem hole304_ok :
    checkScript theRedpart theDruleFork [] c2holes goal304.1 goal304.2.1 goal304.2.2 hole304 =
      true := by
  decide +kernel

/-- Goal of hole 305 of the hub size 9 presentation. -/
def goal305 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr69 .pr55 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr67 .pr59
    (.cons .pr57 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))),
    (.cons6 .pr69 .pr55 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr67 .pr59
    (.cons .pr57 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 305 of the hub size 9 presentation. -/
def hole305 : Script :=
  (.hubcapCut (.one 0 2 (.one 7 4 (.one 8 4 (.two 1 4 7 (.two 2 3 7 (.two 5 6 6 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, .leaf, .leaf])

theorem hole305_ok :
    checkScript theRedpart theDruleFork [] c2holes goal305.1 goal305.2.1 goal305.2.2 hole305 =
      true := by
  decide +kernel

/-- Goal of hole 306 of the hub size 9 presentation. -/
def goal306 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 306 of the hub size 9 presentation. -/
def hole306 : Script :=
  .reducible

theorem hole306_ok :
    checkScript theRedpart theDruleFork [] c2holes goal306.1 goal306.2.1 goal306.2.2 hole306 =
      true := by
  decide +kernel

/-- Goal of hole 307 of the hub size 9 presentation. -/
def goal307 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr57 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 307 of the hub size 9 presentation. -/
def hole307 : Script :=
  (.hubcap (.one 0 5 (.one 1 3 (.one 2 2 (.one 3 3 (.one 5 3 (.one 7 4 (.one 8 4 (.two 4 6 6
    .nil)))))))))

theorem hole307_ok :
    checkScript theRedpart theDruleFork [] c2holes goal307.1 goal307.2.1 goal307.2.2 hole307 =
      true := by
  decide +kernel

/-- Goal of hole 308 of the hub size 9 presentation. -/
def goal308 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 308 of the hub size 9 presentation. -/
def hole308 : Script :=
  (.hubcap (.one 2 3 (.one 5 3 (.one 6 2 (.one 7 4 (.one 8 4 (.two 0 1 8 (.two 3 4 6 .nil))))))))

theorem hole308_ok :
    checkScript theRedpart theDruleFork [] c2holes goal308.1 goal308.2.1 goal308.2.2 hole308 =
      true := by
  decide +kernel

/-- Goal of hole 309 of the hub size 9 presentation. -/
def goal309 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 309 of the hub size 9 presentation. -/
def hole309 : Script :=
  (.hubcap (.one 2 4 (.one 3 2 (.one 4 4 (.one 5 2 (.one 6 2 (.one 7 4 (.one 8 4 (.two 0 1 8
    .nil)))))))))

theorem hole309_ok :
    checkScript theRedpart theDruleFork [] c2holes goal309.1 goal309.2.1 goal309.2.2 hole309 =
      true := by
  decide +kernel

/-- Goal of hole 310 of the hub size 9 presentation. -/
def goal310 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr79 (.cons .pr66 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 310 of the hub size 9 presentation. -/
def hole310 : Script :=
  (.hubcap (.one 5 3 (.one 7 4 (.one 8 4 (.two 0 2 7 (.two 1 3 6 (.two 4 6 6 .nil)))))))

theorem hole310_ok :
    checkScript theRedpart theDruleFork [] c2holes goal310.1 goal310.2.1 goal310.2.2 hole310 =
      true := by
  decide +kernel

/-- Goal of hole 311 of the hub size 9 presentation. -/
def goal311 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr56 (.cons .pr66 .pr79
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 311 of the hub size 9 presentation. -/
def hole311 : Script :=
  (.hubcap (.one 2 4 (.one 3 2 (.one 5 3 (.one 7 4 (.one 8 4 (.two 0 1 8 (.two 4 6 5 .nil))))))))

theorem hole311_ok :
    checkScript theRedpart theDruleFork [] c2holes goal311.1 goal311.2.1 goal311.2.2 hole311 =
      true := by
  decide +kernel

/-- Goal of hole 312 of the hub size 9 presentation. -/
def goal312 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr56 (.cons .pr66 .pr56
    (.cons .pr55 .pr69 (.cons .pr78 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 312 of the hub size 9 presentation. -/
def hole312 : Script :=
  (.hubcap (.one 5 2 (.one 7 4 (.one 8 4 (.two 0 1 8 (.two 2 3 7 (.two 4 6 5 .nil)))))))

theorem hole312_ok :
    checkScript theRedpart theDruleFork [] c2holes goal312.1 goal312.2.1 goal312.2.2 hole312 =
      true := by
  decide +kernel

/-- Goal of hole 313 of the hub size 9 presentation. -/
def goal313 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr56 (.cons .pr66 .pr56
    (.cons .pr55 .pr55 (.cons .pr78 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 313 of the hub size 9 presentation. -/
def hole313 : Script :=
  (.split .fan1 4 5 true false .reducible (.split .fan1 4 6 true false (.hubcap (.one 5 3 (.one 7 4
    (.one 8 4 (.two 0 1 8 (.two 2 3 7 (.two 4 6 4 .nil))))))) (.split .spoke 2 6 false false
    (.split .spoke 3 5 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 4 (.one 3 1 (.one 4 4 (.one
    5 3 (.one 6 2 (.one 7 4 (.one 8 4 .nil)))))))))) (.split .spoke 6 7 true false (.hubcap (.one 0
    5 (.one 3 3 (.one 4 5 (.one 5 3 (.one 6 0 (.one 7 4 (.one 8 4 (.two 1 2 6 .nil))))))))) (.split
    .hat 1 5 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 4 (.one 3 3 (.one 4 5 (.one 5 3 (.one
    6 1 (.one 7 4 (.one 8 4 .nil)))))))))) (.hubcap (.one 0 5 (.one 1 3 (.one 4 5 (.one 5 3 (.one 6
    1 (.one 7 4 (.one 8 4 (.two 2 3 5 .nil)))))))))))) (.split .spoke 3 5 true false (.hubcap (.one
    0 4 (.one 1 3 (.one 2 3 (.one 3 2 (.one 4 4 (.one 5 3 (.one 6 1 (.one 7 4 (.one 8 4
    .nil)))))))))) (.split .spoke 6 7 false false (.hubcap (.one 4 4 (.one 5 3 (.one 6 1 (.one 7 4
    (.one 8 4 (.two 0 1 8 (.two 2 3 6 .nil)))))))) (.hubcap (.one 5 3 (.one 6 2 (.one 7 4 (.one 8 4
    (.two 0 1 8 (.two 0 2 8 (.two 1 4 7 (.two 2 3 6 (.two 3 4 6 .nil)))))))))))))))

theorem hole313_ok :
    checkScript theRedpart theDruleFork [] c2holes goal313.1 goal313.2.1 goal313.2.2 hole313 =
      true := by
  decide +kernel

/-- Goal of hole 314 of the hub size 9 presentation. -/
def goal314 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr57 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 314 of the hub size 9 presentation. -/
def hole314 : Script :=
  (.hubcap (.one 1 3 (.one 3 3 (.one 4 4 (.one 7 4 (.one 8 4 (.two 0 2 6 (.two 5 6 6 .nil))))))))

theorem hole314_ok :
    checkScript theRedpart theDruleFork [] c2holes goal314.1 goal314.2.1 goal314.2.2 hole314 =
      true := by
  decide +kernel

/-- Goal of hole 315 of the hub size 9 presentation. -/
def goal315 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 315 of the hub size 9 presentation. -/
def hole315 : Script :=
  (.hubcap (.one 4 2 (.one 7 4 (.one 8 4 (.two 0 1 8 (.two 2 3 6 (.two 5 6 6 .nil)))))))

theorem hole315_ok :
    checkScript theRedpart theDruleFork [] c2holes goal315.1 goal315.2.1 goal315.2.2 hole315 =
      true := by
  decide +kernel

/-- Goal of hole 316 of the hub size 9 presentation. -/
def goal316 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 316 of the hub size 9 presentation. -/
def hole316 : Script :=
  (.hubcap (.one 0 5 (.one 1 4 (.one 2 4 (.one 3 4 (.one 6 0 (.one 7 4 (.one 8 4 (.two 4 5 5
    .nil)))))))))

theorem hole316_ok :
    checkScript theRedpart theDruleFork [] c2holes goal316.1 goal316.2.1 goal316.2.2 hole316 =
      true := by
  decide +kernel

/-- Goal of hole 317 of the hub size 9 presentation. -/
def goal317 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 317 of the hub size 9 presentation. -/
def hole317 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 1 3 (.one 3 2 (.one 4 4 (.one 7 4 (.one 8 4 (.two 0
    2 8 (.two 5 6 5 .nil)))))))) (.split .spoke 3 5 false false (.hubcap (.one 4 4 (.one 7 4 (.one
    8 4 (.two 0 1 8 (.two 2 3 5 (.two 5 6 5 .nil))))))) (.hubcap (.one 2 4 (.one 3 2 (.one 6 4
    (.one 7 4 (.one 8 4 (.two 0 1 8 (.two 4 5 4 .nil))))))))))

theorem hole317_ok :
    checkScript theRedpart theDruleFork [] c2holes goal317.1 goal317.2.1 goal317.2.2 hole317 =
      true := by
  decide +kernel

/-- Goal of hole 318 of the hub size 9 presentation. -/
def goal318 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 318 of the hub size 9 presentation. -/
def hole318 : Script :=
  (.hubcap (.one 7 4 (.one 8 4 (.two 1 4 7 (.two 5 6 4 (.two 0 2 8 (.two 0 3 8 (.two 2 3 7
    .nil))))))))

theorem hole318_ok :
    checkScript theRedpart theDruleFork [] c2holes goal318.1 goal318.2.1 goal318.2.2 hole318 =
      true := by
  decide +kernel

/-- Goal of hole 319 of the hub size 9 presentation. -/
def goal319 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr79
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 319 of the hub size 9 presentation. -/
def hole319 : Script :=
  (.hubcap (.one 2 4 (.one 3 2 (.one 7 4 (.one 8 4 (.two 0 1 8 (.two 4 5 5 (.two 4 6 6 (.two 5 6 6
    .nil)))))))))

theorem hole319_ok :
    checkScript theRedpart theDruleFork [] c2holes goal319.1 goal319.2.1 goal319.2.2 hole319 =
      true := by
  decide +kernel

/-- Goal of hole 320 of the hub size 9 presentation. -/
def goal320 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr66 .pr56
    (.cons .pr67 .pr79 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 320 of the hub size 9 presentation. -/
def hole320 : Script :=
  (.hubcap (.one 5 2 (.one 6 3 (.one 7 4 (.one 8 4 (.two 2 3 7 (.two 0 1 8 (.two 0 4 7 (.two 1 4 6
    .nil)))))))))

theorem hole320_ok :
    checkScript theRedpart theDruleFork [] c2holes goal320.1 goal320.2.1 goal320.2.2 hole320 =
      true := by
  decide +kernel

/-- Goal of hole 321 of the hub size 9 presentation. -/
def goal321 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons6 .pr56
    .pr55 (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil))))))))), (.cons6 .pr69 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59
    (.cons6 .pr56 .pr55 (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil))))))))))

/-- Hole 321 of the hub size 9 presentation. -/
def hole321 : Script :=
  (.hubcap (.one 4 1 (.one 7 4 (.one 8 4 (.two 0 1 8 (.two 2 3 7 (.two 5 6 6 .nil)))))))

theorem hole321_ok :
    checkScript theRedpart theDruleFork [] c2holes goal321.1 goal321.2.1 goal321.2.2 hole321 =
      true := by
  decide +kernel

/-- Goal of hole 322 of the hub size 9 presentation. -/
def goal322 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons6 .pr56
    .pr69 (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil))))))))))

/-- Hole 322 of the hub size 9 presentation. -/
def hole322 : Script :=
  (.split .spoke 2 6 true false (.hubcap (.one 0 4 (.one 1 3 (.one 4 3 (.one 7 4 (.one 8 4 (.two 2
    3 5 (.two 5 6 6 .nil)))))))) (.split .spoke 3 5 false false (.hubcap (.one 0 4 (.one 1 2 (.one
    2 4 (.one 3 1 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 4 .nil)))))))))) (.split .spoke 5
    6 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 4 (.one 3 3 (.one 4 3 (.one 7 4 (.one 8 4
    (.two 5 6 6 .nil))))))))) (.split .hat 6 5 true false .reducible (.split .hat 1 6 true false
    (.hubcap (.one 1 2 (.one 3 3 (.one 4 4 (.one 7 4 (.one 8 4 (.two 0 2 7 (.two 5 6 6 .nil))))))))
    (.split .hat 2 5 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 3 (.one 3 3 (.one 4 4 (.one 7
    4 (.one 8 4 (.two 5 6 6 .nil))))))))) (.split .hat 3 5 false false (.hubcap (.one 0 4 (.one 1 2
    (.one 2 3 (.one 3 3 (.one 4 4 (.one 7 4 (.one 8 4 (.two 5 6 6 .nil))))))))) (.split .fan1 5 5
    true false .reducible (.split .hat 4 5 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 4 (.one
    3 2 (.one 4 3 (.one 5 2 (.one 6 4 (.one 7 4 (.one 8 4 .nil)))))))))) (.split .fan1 2 5 true
    false .reducible (.split .hat 5 5 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 4 (.one 3 3
    (.one 4 3 (.one 5 3 (.one 6 3 (.one 7 4 (.one 8 4 .nil)))))))))) (.hubcap (.one 0 4 (.one 1 2
    (.one 2 4 (.one 3 3 (.one 4 4 (.one 7 4 (.one 8 4 (.two 5 6 5 .nil))))))))))))))))))))

theorem hole322_ok :
    checkScript theRedpart theDruleFork [] c2holes goal322.1 goal322.2.1 goal322.2.2 hole322 =
      true := by
  decide +kernel

/-- Goal of hole 323 of the hub size 9 presentation. -/
def goal323 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons6 .pr69 .pr69 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons6 .pr56
    .pr69 (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil))))))))))

/-- Hole 323 of the hub size 9 presentation. -/
def hole323 : Script :=
  (.split .spoke 5 6 false false (.hubcap (.one 4 2 (.one 7 4 (.one 8 4 (.two 0 1 8 (.two 2 3 6
    (.two 5 6 6 .nil))))))) (.split .hat 6 5 true false .reducible (.split .spoke 2 6 true false
    (.hubcap (.one 4 3 (.one 7 4 (.one 8 4 (.two 0 1 8 (.two 2 3 6 (.two 5 6 5 .nil))))))) (.split
    .spoke 3 5 false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 4 (.one 3 1 (.one 4 3 (.one 5 2
    (.one 6 4 (.one 7 4 (.one 8 4 .nil)))))))))) (.hubcap (.one 1 3 (.one 3 3 (.one 6 4 (.one 7 4
    (.one 8 4 (.two 0 2 7 (.two 4 5 5 .nil))))))))))))

theorem hole323_ok :
    checkScript theRedpart theDruleFork [] c2holes goal323.1 goal323.2.1 goal323.2.2 hole323 =
      true := by
  decide +kernel

/-- Goal of hole 324 of the hub size 9 presentation. -/
def goal324 : ScriptGoal :=
  ([(.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 324 of the hub size 9 presentation. -/
def hole324 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 3 (.one 6 5 (.one 7 4 (.one 8 4 (.two 4 5 8
    .nil)))))))))

theorem hole324_ok :
    checkScript theRedpart theDruleFork [] c2holes goal324.1 goal324.2.1 goal324.2.2 hole324 =
      true := by
  decide +kernel

/-- The goals of the holes of part 8. -/
def part8Holes : List ScriptGoal :=
  [goal294, goal295, goal296, goal297, goal298, goal299, goal300, goal301, goal302, goal303,
    goal304, goal305, goal306, goal307, goal308, goal309, goal310, goal311, goal312, goal313,
    goal314, goal315, goal316, goal317, goal318, goal319, goal320, goal321, goal322, goal323,
    goal324]

theorem part8Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part8Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole294_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole295_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole296_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole297_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole298_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole299_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole300_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole301_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole302_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole303_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole304_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole305_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole306_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole307_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole308_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole309_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole310_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole311_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole312_ok, ?_⟩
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present9
