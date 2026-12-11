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
# Presentation for hub size 9, part 6

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): subtrees of the presentation script for hub size 9, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Goal of hole 211 of the hub size 9 presentation. -/
def goal211 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 211 of the hub size 9 presentation. -/
def hole211 : Script :=
  (.hubcap (.one 0 4 (.one 1 3 (.one 2 3 (.one 4 3 (.one 5 3 (.one 7 4 (.one 8 4 (.two 3 6 6
    .nil)))))))))

theorem hole211_ok :
    checkScript theRedpart theDruleFork [] c2holes goal211.1 goal211.2.1 goal211.2.2 hole211 =
      true := by
  decide +kernel

/-- Goal of hole 212 of the hub size 9 presentation. -/
def goal212 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 212 of the hub size 9 presentation. -/
def hole212 : Script :=
  (.hubcap (.one 1 4 (.one 2 4 (.one 3 1 (.one 4 3 (.one 5 3 (.one 7 4 (.one 8 4 (.two 0 6 7
    .nil)))))))))

theorem hole212_ok :
    checkScript theRedpart theDruleFork [] c2holes goal212.1 goal212.2.1 goal212.2.2 hole212 =
      true := by
  decide +kernel

/-- Goal of hole 213 of the hub size 9 presentation. -/
def goal213 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 213 of the hub size 9 presentation. -/
def hole213 : Script :=
  (.split .spoke 6 7 false false (.hubcap (.one 1 4 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5 3 (.one 6
    1 (.one 8 4 (.two 0 7 7 .nil))))))))) (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 3
    (.one 2 3 (.one 4 3 (.one 5 3 (.one 7 4 (.one 8 4 (.two 3 6 7 .nil))))))))) (.split .hat 3 5
    true false .reducible (.split .hat 5 6 true false (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one
    3 2 (.one 4 3 (.one 5 3 (.one 8 4 (.two 6 7 6 .nil))))))))) (.split .hat 7 6 false false
    (.hubcap (.one 1 4 (.one 2 4 (.one 4 3 (.one 5 3 (.one 8 4 (.two 0 7 7 (.two 3 6 5 .nil))))))))
    (.split .hat 7 5 true false (.hubcap (.one 0 2 (.one 1 4 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5
    3 (.one 6 4 (.one 7 3 (.one 8 3 .nil)))))))))) (.split .hat 1 6 false false (.hubcap (.one 1 4
    (.one 2 4 (.one 4 3 (.one 5 3 (.one 8 4 (.two 0 7 6 (.two 3 6 6 .nil)))))))) (.split .hat 3 6
    false false (.hubcap (.one 1 4 (.one 2 4 (.one 4 3 (.one 5 3 (.one 8 4 (.two 0 7 7 (.two 3 6 5
    .nil)))))))) (.split .hat 8 5 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 4 3
    (.one 5 3 (.one 7 3 (.one 8 3 (.two 3 6 5 .nil))))))))) (.hubcap (.one 0 2 (.one 1 4 (.one 2 4
    (.one 4 3 (.one 5 3 (.one 7 4 (.one 8 4 (.two 3 6 6 .nil))))))))))))))))))

theorem hole213_ok :
    checkScript theRedpart theDruleFork [] c2holes goal213.1 goal213.2.1 goal213.2.2 hole213 =
      true := by
  decide +kernel

/-- Goal of hole 214 of the hub size 9 presentation. -/
def goal214 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr77 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 214 of the hub size 9 presentation. -/
def hole214 : Script :=
  (.hubcapCut (.one 1 4 (.one 2 4 (.one 4 3 (.one 7 4 (.one 8 4 (.two 0 3 7 (.two 5 6 4 .nil)))))))
    [.leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 220) (.node (.hole 221) (.node (.hole 222)
    (.node (.hole 223) (.node (.hole 224) (.node (.hole 225) (.node (.hole 226) (.node (.hole 227)
    (.node (.hole 228) (.node (.hole 229) (.node (.hole 230) (.node (.hole 231) (.node (.hole 232)
    (.node (.hole 233) (.node (.hole 234) (.node (.hole 235) (.node (.hole 236) (.node (.hole 237)
    (.node (.hole 238) (.node (.hole 239) (.node (.hole 240) (.node (.hole 241) (.node (.hole 242)
    (.node (.hole 243) (.hole 244))))))))))))))))))))))))), .leaf])

theorem hole214_ok :
    checkScript theRedpart theDruleFork [] c2holes goal214.1 goal214.2.1 goal214.2.2 hole214 =
      true := by
  decide +kernel

/-- Goal of hole 215 of the hub size 9 presentation. -/
def goal215 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 215 of the hub size 9 presentation. -/
def hole215 : Script :=
  (.hubcap (.one 0 0 (.one 2 4 (.one 4 4 (.one 5 4 (.one 6 2 (.one 7 4 (.one 8 4 (.two 1 3 8
    .nil)))))))))

theorem hole215_ok :
    checkScript theRedpart theDruleFork [] c2holes goal215.1 goal215.2.1 goal215.2.2 hole215 =
      true := by
  decide +kernel

/-- Goal of hole 216 of the hub size 9 presentation. -/
def goal216 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 216 of the hub size 9 presentation. -/
def hole216 : Script :=
  (.split .spoke 3 8 false false (.hubcap (.one 1 4 (.one 2 4 (.one 3 0 (.one 5 4 (.one 6 2 (.one 7
    4 (.one 8 4 (.two 0 4 8 .nil))))))))) (.split .spoke 0 6 true true (.split .spoke 3 6 true
    false .reducible (.split .spoke 3 7 false false (.hubcap (.one 0 5 (.one 1 4 (.one 3 1 (.one 6
    2 (.one 8 4 (.two 2 4 7 (.two 5 7 7 .nil)))))))) (.split .hat 3 5 true false .reducible (.split
    .hat 4 5 true false .reducible (.split .spoke 5 5 false false (.hubcap (.one 0 5 (.one 1 4
    (.one 2 4 (.one 3 2 (.one 4 3 (.one 5 2 (.one 6 2 (.one 7 4 (.one 8 4 .nil)))))))))) (.hubcap
    (.one 0 4 (.one 1 4 (.one 2 3 (.one 3 2 (.one 4 4 (.one 5 4 (.one 6 2 (.one 7 3 (.one 8 4
    .nil))))))))))))))) (.split .spoke 3 6 true false (.split .spoke 0 7 false false (.hubcap (.one
    0 1 (.one 2 4 (.one 4 4 (.one 6 2 (.one 8 4 (.two 1 3 8 (.two 5 7 7 .nil)))))))) (.split .hat 1
    5 true false .reducible (.split .hat 0 5 true false .reducible (.split .spoke 5 5 true false
    (.similar 0 3 false) (.split .fan1 5 5 true false .reducible (.hubcap (.one 0 2 (.one 2 4 (.one
    4 4 (.one 7 4 (.one 8 4 (.two 1 3 8 (.two 5 6 4 .nil))))))))))))) (.split .spoke 0 7 false
    false (.hubcap (.one 0 1 (.one 1 4 (.one 4 4 (.one 5 4 (.one 6 2 (.one 7 4 (.one 8 4 (.two 2 3
    7 .nil))))))))) (.split .hat 1 5 true false (.hubcap (.one 0 4 (.one 1 3 (.one 2 3 (.one 5 4
    (.one 6 2 (.one 7 4 (.one 8 4 (.two 3 4 6 .nil))))))))) (.split .spoke 3 7 false false (.hubcap
    (.one 1 4 (.one 2 4 (.one 5 4 (.one 6 2 (.one 8 4 (.two 0 7 7 (.two 3 4 5 .nil)))))))) (.split
    .spoke 5 5 false false (.hubcap (.one 1 4 (.one 4 3 (.one 5 3 (.one 6 2 (.one 8 4 (.two 0 7 7
    (.two 2 3 7 .nil)))))))) (.split .hat 2 5 false false (.similar 1 6 false) (.split .hat 8 5
    false false (.similar 1 3 false) (.split .hat 3 5 true false .reducible (.split .hat 4 5 true
    false .reducible (.split .hat 6 5 true false .reducible (.split .hat 0 5 true false .reducible
    (.hubcap (.one 0 2 (.one 1 4 (.one 2 4 (.one 3 2 (.one 4 4 (.one 5 4 (.one 6 2 (.one 7 4 (.one
    8 4 .nil)))))))))))))))))))))))

theorem hole216_ok :
    checkScript theRedpart theDruleFork [] c2holes goal216.1 goal216.2.1 goal216.2.2 hole216 =
      true := by
  decide +kernel

/-- Goal of hole 217 of the hub size 9 presentation. -/
def goal217 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 217 of the hub size 9 presentation. -/
def hole217 : Script :=
  (.split .hat 8 6 true false .reducible (.split .spoke 5 5 true false (.similar 0 3 false) (.split
    .fan1 5 5 true false .reducible (.split .spoke 6 7 false false (.hubcapCut (.one 1 4 (.one 2 4
    (.one 4 4 (.one 5 3 (.one 6 0 (.one 7 3 (.one 8 4 (.two 0 3 7 .nil)))))))) [.leaf, .leaf,
    .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 245) (.node (.hole 246) (.node (.hole 247)
    (.node (.hole 248) (.node (.hole 249) (.node (.hole 250) (.node (.hole 251) (.node (.hole 252)
    (.node (.hole 253) (.node (.hole 254) (.node (.hole 255) (.node (.hole 256) (.node (.hole 257)
    (.hole 258))))))))))))))]) (.split .spoke 0 6 false false (.hubcapCut (.one 1 4 (.one 2 4 (.one
    5 3 (.one 7 3 (.one 8 3 (.two 0 3 7 (.two 4 6 6 .nil))))))) [.leaf, .leaf, .leaf, .leaf, .leaf,
    (.node (.hole 259) (.node (.hole 260) (.node (.hole 261) (.node (.hole 262) (.node (.hole 263)
    (.node (.hole 264) (.node (.hole 265) (.node (.hole 266) (.node (.hole 267) (.hole
    268)))))))))), .leaf]) (.hubcap (.one 0 5 (.one 1 4 (.one 2 4 (.one 4 3 (.one 6 3 (.one 7 3
    (.one 8 4 (.two 3 5 4 .nil))))))))))))))

theorem hole217_ok :
    checkScript theRedpart theDruleFork [] c2holes goal217.1 goal217.2.1 goal217.2.2 hole217 =
      true := by
  decide +kernel

/-- Goal of hole 218 of the hub size 9 presentation. -/
def goal218 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 218 of the hub size 9 presentation. -/
def hole218 : Script :=
  (.hubcap (.one 0 2 (.one 1 3 (.one 2 3 (.one 3 2 (.one 4 4 (.one 5 4 (.one 7 4 (.two 6 8 8
    .nil)))))))))

theorem hole218_ok :
    checkScript theRedpart theDruleFork [] c2holes goal218.1 goal218.2.1 goal218.2.2 hole218 =
      true := by
  decide +kernel

/-- Goal of hole 219 of the hub size 9 presentation. -/
def goal219 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 219 of the hub size 9 presentation. -/
def hole219 : Script :=
  (.split .spoke 0 7 false false (.hubcap (.one 0 1 (.one 2 4 (.one 4 3 (.one 7 4 (.one 8 4 (.two 1
    3 8 (.two 5 6 6 .nil)))))))) (.split .spoke 3 7 false false (.hubcap (.one 0 5 (.one 1 4 (.one
    4 2 (.one 7 4 (.one 8 4 (.two 2 3 5 (.two 5 6 6 .nil)))))))) (.split .spoke 3 6 false false
    (.split .hat 1 5 true false (.hubcap (.one 0 5 (.one 2 3 (.one 4 2 (.one 7 4 (.one 8 4 (.two 1
    3 6 (.two 5 6 6 .nil)))))))) (.split .spoke 0 6 false false (.hubcap (.one 1 4 (.one 4 2 (.one
    5 4 (.one 7 4 (.one 8 4 (.two 0 6 5 (.two 2 3 7 .nil)))))))) (.split .hat 3 5 true false
    .reducible (.split .hat 4 5 true false .reducible (.split .hat 7 5 true false .reducible
    (.split .hat 1 6 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 2 (.one 4 2 (.one 7
    4 (.one 8 4 (.two 5 6 6 .nil))))))))) (.split .fan1 0 5 true false .reducible (.split .hat 2 5
    false false (.hubcap (.one 0 5 (.one 1 3 (.one 2 3 (.one 3 2 (.one 4 2 (.one 5 4 (.one 6 3
    (.one 7 4 (.one 8 4 .nil)))))))))) (.hubcap (.one 1 4 (.one 2 4 (.one 3 2 (.one 4 2 (.one 8 4
    (.two 0 7 8 (.two 5 6 6 .nil)))))))))))))))) (.split .spoke 0 6 true false .reducible (.split
    .hat 1 5 true false .reducible (.split .hat 0 5 true false .reducible (.split .hat 4 5 false
    false (.hubcap (.one 0 2 (.one 1 4 (.one 2 4 (.one 3 4 (.one 4 2 (.one 7 4 (.one 8 4 (.two 5 6
    6 .nil))))))))) (.hubcap (.one 0 2 (.one 2 4 (.one 4 3 (.one 7 4 (.one 8 4 (.two 1 3 8 (.two 5
    6 5 .nil)))))))))))))))

theorem hole219_ok :
    checkScript theRedpart theDruleFork [] c2holes goal219.1 goal219.2.1 goal219.2.2 hole219 =
      true := by
  decide +kernel

/-- Goal of hole 220 of the hub size 9 presentation. -/
def goal220 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 220 of the hub size 9 presentation. -/
def hole220 : Script :=
  .reducible

theorem hole220_ok :
    checkScript theRedpart theDruleFork [] c2holes goal220.1 goal220.2.1 goal220.2.2 hole220 =
      true := by
  decide +kernel

/-- Goal of hole 221 of the hub size 9 presentation. -/
def goal221 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 221 of the hub size 9 presentation. -/
def hole221 : Script :=
  .reducible

theorem hole221_ok :
    checkScript theRedpart theDruleFork [] c2holes goal221.1 goal221.2.1 goal221.2.2 hole221 =
      true := by
  decide +kernel

/-- Goal of hole 222 of the hub size 9 presentation. -/
def goal222 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 222 of the hub size 9 presentation. -/
def hole222 : Script :=
  .reducible

theorem hole222_ok :
    checkScript theRedpart theDruleFork [] c2holes goal222.1 goal222.2.1 goal222.2.2 hole222 =
      true := by
  decide +kernel

/-- Goal of hole 223 of the hub size 9 presentation. -/
def goal223 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 223 of the hub size 9 presentation. -/
def hole223 : Script :=
  (.hubcap (.one 0 1 (.one 1 4 (.one 4 3 (.one 7 4 (.one 8 4 (.two 2 3 6 (.two 5 6 8 .nil))))))))

theorem hole223_ok :
    checkScript theRedpart theDruleFork [] c2holes goal223.1 goal223.2.1 goal223.2.2 hole223 =
      true := by
  decide +kernel

/-- Goal of hole 224 of the hub size 9 presentation. -/
def goal224 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 224 of the hub size 9 presentation. -/
def hole224 : Script :=
  .reducible

theorem hole224_ok :
    checkScript theRedpart theDruleFork [] c2holes goal224.1 goal224.2.1 goal224.2.2 hole224 =
      true := by
  decide +kernel

/-- Goal of hole 225 of the hub size 9 presentation. -/
def goal225 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 225 of the hub size 9 presentation. -/
def hole225 : Script :=
  (.hubcap (.one 1 4 (.one 2 4 (.one 3 0 (.one 4 3 (.one 5 4 (.one 7 4 (.one 8 4 (.two 0 6 7
    .nil)))))))))

theorem hole225_ok :
    checkScript theRedpart theDruleFork [] c2holes goal225.1 goal225.2.1 goal225.2.2 hole225 =
      true := by
  decide +kernel

/-- Goal of hole 226 of the hub size 9 presentation. -/
def goal226 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59
    (.cons6 .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 226 of the hub size 9 presentation. -/
def hole226 : Script :=
  (.split .spoke 3 7 false false (.split .hat 1 6 false false (.hubcap (.one 1 4 (.one 4 3 (.one 8
    4 (.two 0 7 6 (.two 2 3 5 (.two 5 6 8 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0
    3 (.one 1 3 (.one 2 3 (.one 3 2 (.one 4 3 (.one 7 4 (.one 8 4 (.two 5 6 8 .nil))))))))) (.split
    .hat 3 5 true false .reducible (.split .hat 4 5 false false (.hubcap (.one 0 4 (.one 1 4 (.one
    2 4 (.one 3 0 (.one 4 3 (.one 7 4 (.one 8 4 (.two 5 6 7 .nil))))))))) (.split .hat 6 6 false
    false (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 1 (.one 4 3 (.one 5 3 (.one 6 3 (.one 7 4
    (.one 8 4 .nil)))))))))) (.split .hat 6 5 true false (.hubcap (.one 1 4 (.one 2 4 (.one 3 1
    (.one 4 3 (.one 5 4 (.one 7 4 (.one 8 4 (.two 0 6 6 .nil))))))))) (.split .fan1 6 5 true false
    .reducible (.split .hat 7 6 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 1 (.one
    4 3 (.one 5 3 (.one 6 3 (.one 7 4 (.one 8 4 .nil)))))))))) (.split .hat 7 5 true false (.hubcap
    (.one 0 2 (.one 1 4 (.one 2 4 (.one 3 1 (.one 4 3 (.one 5 3 (.one 6 4 (.one 7 4 (.one 8 3
    .nil)))))))))) (.split .hat 8 5 false false (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 1
    (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 3 (.one 8 3 .nil)))))))))) (.hubcap (.one 0 2 (.one 1 4
    (.one 2 4 (.one 3 1 (.one 4 3 (.one 7 4 (.one 8 4 (.two 5 6 8 .nil))))))))))))))))))) (.split
    .hat 4 5 true false .reducible (.split .hat 1 6 false false (.hubcap (.one 1 4 (.one 4 3 (.one
    8 4 (.two 0 7 6 (.two 2 3 6 (.two 5 6 7 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one
    0 3 (.one 1 3 (.one 2 3 (.one 3 3 (.one 4 3 (.one 7 4 (.one 8 4 (.two 5 6 7 .nil)))))))))
    (.split .hat 3 5 true false .reducible (.split .hat 6 6 false false (.hubcap (.one 0 4 (.one 1
    4 (.one 2 4 (.one 3 2 (.one 4 3 (.one 5 2 (.one 6 3 (.one 7 4 (.one 8 4 .nil)))))))))) (.split
    .hat 7 6 false false (.hubcap (.one 1 4 (.one 2 4 (.one 3 2 (.one 4 3 (.one 8 4 (.two 0 7 7
    (.two 5 6 6 .nil)))))))) (.split .hat 7 5 true false (.hubcap (.one 0 2 (.one 1 4 (.one 2 4
    (.one 3 2 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 3 .nil)))))))))) (.split .fan1 6 5
    true false .reducible (.split .hat 6 5 true false (.hubcap (.one 1 4 (.one 2 4 (.one 3 2 (.one
    4 3 (.one 5 3 (.one 7 4 (.one 8 4 (.two 0 6 6 .nil))))))))) (.split .hat 8 5 false false
    (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 2 (.one 4 3 (.one 5 3 (.one 6 4 (.one 7 3 (.one
    8 3 .nil)))))))))) (.hubcap (.one 0 2 (.one 1 4 (.one 2 4 (.one 3 2 (.one 4 3 (.one 7 4 (.one 8
    4 (.two 5 6 7 .nil))))))))))))))))))))

theorem hole226_ok :
    checkScript theRedpart theDruleFork [] c2holes goal226.1 goal226.2.1 goal226.2.2 hole226 =
      true := by
  decide +kernel

/-- Goal of hole 227 of the hub size 9 presentation. -/
def goal227 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 227 of the hub size 9 presentation. -/
def hole227 : Script :=
  (.similar 0 6 false)

theorem hole227_ok :
    checkScript theRedpart theDruleFork [] c2holes goal227.1 goal227.2.1 goal227.2.2 hole227 =
      true := by
  decide +kernel

/-- Goal of hole 228 of the hub size 9 presentation. -/
def goal228 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 228 of the hub size 9 presentation. -/
def hole228 : Script :=
  (.hubcap (.one 0 0 (.one 1 3 (.one 2 4 (.one 3 4 (.one 7 4 (.one 8 4 (.two 4 5 7 (.two 4 6 8
    (.two 5 6 8 .nil))))))))))

theorem hole228_ok :
    checkScript theRedpart theDruleFork [] c2holes goal228.1 goal228.2.1 goal228.2.2 hole228 =
      true := by
  decide +kernel

/-- Goal of hole 229 of the hub size 9 presentation. -/
def goal229 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 229 of the hub size 9 presentation. -/
def hole229 : Script :=
  (.hubcap (.one 0 5 (.one 1 3 (.one 2 0 (.one 7 4 (.one 8 4 (.two 3 6 7 (.two 4 5 7 .nil))))))))

theorem hole229_ok :
    checkScript theRedpart theDruleFork [] c2holes goal229.1 goal229.2.1 goal229.2.2 hole229 =
      true := by
  decide +kernel

/-- Goal of hole 230 of the hub size 9 presentation. -/
def goal230 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 230 of the hub size 9 presentation. -/
def hole230 : Script :=
  (.hubcap (.one 0 5 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4 (.one 8 4 (.two 1 2 7
    .nil)))))))))

theorem hole230_ok :
    checkScript theRedpart theDruleFork [] c2holes goal230.1 goal230.2.1 goal230.2.2 hole230 =
      true := by
  decide +kernel

/-- Goal of hole 231 of the hub size 9 presentation. -/
def goal231 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 231 of the hub size 9 presentation. -/
def hole231 : Script :=
  (.hubcapCut (.one 4 4 (.one 5 3 (.one 6 0 (.one 7 4 (.one 8 4 (.two 0 2 8 (.two 1 3 7 .nil)))))))
    [.leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 269) (.node (.hole 270) (.node (.hole 271)
    (.node (.hole 272) (.node (.hole 273) (.node (.hole 274) (.node (.hole 275) (.node (.hole 276)
    (.node (.hole 277) (.node (.hole 278) (.node (.hole 279) (.node (.hole 280) (.node (.hole 281)
    (.node (.hole 282) (.node (.hole 283) (.node (.hole 284) (.node (.hole 285) (.hole
    286)))))))))))))))))), .leaf])

theorem hole231_ok :
    checkScript theRedpart theDruleFork [] c2holes goal231.1 goal231.2.1 goal231.2.2 hole231 =
      true := by
  decide +kernel

/-- Goal of hole 232 of the hub size 9 presentation. -/
def goal232 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 232 of the hub size 9 presentation. -/
def hole232 : Script :=
  (.hubcap (.one 0 5 (.one 1 4 (.one 2 3 (.one 3 0 (.one 4 3 (.one 5 4 (.one 8 4 (.two 6 7 7
    .nil)))))))))

theorem hole232_ok :
    checkScript theRedpart theDruleFork [] c2holes goal232.1 goal232.2.1 goal232.2.2 hole232 =
      true := by
  decide +kernel

/-- Goal of hole 233 of the hub size 9 presentation. -/
def goal233 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 233 of the hub size 9 presentation. -/
def hole233 : Script :=
  (.hubcap (.one 0 4 (.one 7 4 (.one 8 4 (.two 1 4 6 (.two 2 3 6 (.two 5 6 6 .nil)))))))

theorem hole233_ok :
    checkScript theRedpart theDruleFork [] c2holes goal233.1 goal233.2.1 goal233.2.2 hole233 =
      true := by
  decide +kernel

/-- Goal of hole 234 of the hub size 9 presentation. -/
def goal234 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 234 of the hub size 9 presentation. -/
def hole234 : Script :=
  (.split .fan1 0 5 true false .reducible (.split .spoke 5 6 false false (.hubcap (.one 0 5 (.one 7
    4 (.one 8 4 (.two 1 4 6 (.two 2 3 5 (.two 5 6 6 .nil))))))) (.split .spoke 6 6 true false
    .reducible (.split .hat 2 5 false false (.hubcap (.one 0 5 (.one 1 3 (.one 4 4 (.one 5 3 (.one
    8 4 (.two 2 3 4 (.two 6 7 7 .nil)))))))) (.hubcap (.one 8 4 (.two 0 7 8 (.two 1 3 6 (.two 2 4 6
    (.two 5 6 6 .nil))))))))))

theorem hole234_ok :
    checkScript theRedpart theDruleFork [] c2holes goal234.1 goal234.2.1 goal234.2.2 hole234 =
      true := by
  decide +kernel

/-- Goal of hole 235 of the hub size 9 presentation. -/
def goal235 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 235 of the hub size 9 presentation. -/
def hole235 : Script :=
  (.hubcap (.one 0 4 (.one 1 3 (.one 2 3 (.one 3 0 (.one 4 3 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8
    4 .nil))))))))))

theorem hole235_ok :
    checkScript theRedpart theDruleFork [] c2holes goal235.1 goal235.2.1 goal235.2.2 hole235 =
      true := by
  decide +kernel

/-- Goal of hole 236 of the hub size 9 presentation. -/
def goal236 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 236 of the hub size 9 presentation. -/
def hole236 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 4 4 (.one 7 4 (.one 8 4 (.two 2 3 6 (.two 5 6 8 .nil))))))))

theorem hole236_ok :
    checkScript theRedpart theDruleFork [] c2holes goal236.1 goal236.2.1 goal236.2.2 hole236 =
      true := by
  decide +kernel

/-- Goal of hole 237 of the hub size 9 presentation. -/
def goal237 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 237 of the hub size 9 presentation. -/
def hole237 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 0 2 (.one 1 3 (.one 4 3 (.one 7 4 (.one 8 4 (.two 2
    3 6 (.two 5 6 8 .nil)))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 3 (.one
    2 4 (.one 3 4 (.one 4 3 (.one 7 4 (.one 8 4 (.two 5 6 6 .nil))))))))) (.split .spoke 6 6 false
    false (.hubcap (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 4 (.one 5 3 (.two 0 7 5 (.two 6 8 7
    .nil)))))))) (.hubcap (.one 0 2 (.one 1 3 (.one 4 3 (.one 7 4 (.one 8 4 (.two 2 3 7 (.two 5 6 7
    .nil)))))))))))

theorem hole237_ok :
    checkScript theRedpart theDruleFork [] c2holes goal237.1 goal237.2.1 goal237.2.2 hole237 =
      true := by
  decide +kernel

/-- Goal of hole 238 of the hub size 9 presentation. -/
def goal238 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 238 of the hub size 9 presentation. -/
def hole238 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 1 2 (.one 4 3 (.one 5 4 (.one 6 5 (.one 7
    4 (.one 8 4 (.two 2 3 4 .nil))))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 4 (.one 1
    3 (.one 2 3 (.one 3 4 (.one 4 2 (.one 7 4 (.one 8 4 (.two 5 6 6 .nil))))))))) (.split .spoke 6
    6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 4 3 (.one 5 3 (.one 8 4 (.two 2 3 6 (.two 6 7
    7 .nil)))))))) (.hubcap (.one 0 3 (.one 1 3 (.one 4 3 (.one 7 4 (.one 8 4 (.two 2 3 5 (.two 5 6
    8 .nil)))))))))))

theorem hole238_ok :
    checkScript theRedpart theDruleFork [] c2holes goal238.1 goal238.2.1 goal238.2.2 hole238 =
      true := by
  decide +kernel

/-- Goal of hole 239 of the hub size 9 presentation. -/
def goal239 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 239 of the hub size 9 presentation. -/
def hole239 : Script :=
  (.split .spoke 5 6 false false (.hubcap (.one 4 3 (.one 7 4 (.one 8 4 (.two 0 1 6 (.two 2 3 7
    (.two 5 6 6 .nil))))))) (.split .spoke 6 6 true false (.hubcap (.one 0 3 (.one 1 3 (.one 4 3
    (.one 7 4 (.one 8 4 (.two 2 3 6 (.two 5 6 7 .nil)))))))) (.split .spoke 2 6 false false
    (.hubcap (.one 0 4 (.one 1 2 (.one 4 4 (.one 5 3 (.one 8 4 (.two 2 3 6 (.two 6 7 7 .nil))))))))
    (.hubcap (.one 1 3 (.one 4 4 (.one 5 3 (.two 0 7 6 (.two 2 3 7 (.two 6 8 7 .nil))))))))))

theorem hole239_ok :
    checkScript theRedpart theDruleFork [] c2holes goal239.1 goal239.2.1 goal239.2.2 hole239 =
      true := by
  decide +kernel

/-- Goal of hole 240 of the hub size 9 presentation. -/
def goal240 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 240 of the hub size 9 presentation. -/
def hole240 : Script :=
  (.similar 0 5 true)

theorem hole240_ok :
    checkScript theRedpart theDruleFork [] c2holes goal240.1 goal240.2.1 goal240.2.2 hole240 =
      true := by
  decide +kernel

/-- Goal of hole 241 of the hub size 9 presentation. -/
def goal241 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 241 of the hub size 9 presentation. -/
def hole241 : Script :=
  (.hubcapCut (.one 0 0 (.one 7 4 (.one 8 4 (.two 1 4 6 (.two 2 6 8 (.two 3 5 8 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, .leaf, (.node (.hole 287) (.node (.hole 288) (.node (.hole 289) (.node
    (.hole 290) (.node (.hole 291) (.node (.hole 292) (.node (.hole 293) (.node (.hole 294) (.node
    (.hole 295) (.node (.hole 296) (.node (.hole 297) (.node (.hole 298) (.node (.hole 299) (.node
    (.hole 300) (.hole 301)))))))))))))))])

theorem hole241_ok :
    checkScript theRedpart theDruleFork [] c2holes goal241.1 goal241.2.1 goal241.2.2 hole241 =
      true := by
  decide +kernel

/-- Goal of hole 242 of the hub size 9 presentation. -/
def goal242 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 242 of the hub size 9 presentation. -/
def hole242 : Script :=
  (.hubcapCut (.one 0 3 (.one 1 0 (.one 2 3 (.one 7 4 (.one 8 4 (.two 3 5 8 (.two 4 6 8 .nil)))))))
    [.leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 302) (.node (.hole 303) (.node (.hole 304)
    (.node (.hole 305) (.node (.hole 306) (.node (.hole 307) (.node (.hole 308) (.node (.hole 309)
    (.node (.hole 310) (.node (.hole 311) (.node (.hole 312) (.node (.hole 313) (.node (.hole 314)
    (.node (.hole 315) (.hole 316))))))))))))))), .leaf])

theorem hole242_ok :
    checkScript theRedpart theDruleFork [] c2holes goal242.1 goal242.2.1 goal242.2.2 hole242 =
      true := by
  decide +kernel

/-- Goal of hole 243 of the hub size 9 presentation. -/
def goal243 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 243 of the hub size 9 presentation. -/
def hole243 : Script :=
  (.hubcapCut (.one 1 4 (.one 2 3 (.one 3 0 (.one 4 3 (.one 5 4 (.one 7 4 (.one 8 4 (.two 0 6 8
    .nil)))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 317) (.node (.hole
    318) (.node (.hole 319) (.node (.hole 320) (.node (.hole 321) (.node (.hole 322) (.node (.hole
    323) (.node (.hole 324) (.node (.hole 325) (.node (.hole 326) (.node (.hole 327) (.node (.hole
    328) (.node (.hole 329) (.node (.hole 330) (.hole 331)))))))))))))))])

theorem hole243_ok :
    checkScript theRedpart theDruleFork [] c2holes goal243.1 goal243.2.1 goal243.2.2 hole243 =
      true := by
  decide +kernel

/-- Goal of hole 244 of the hub size 9 presentation. -/
def goal244 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 244 of the hub size 9 presentation. -/
def hole244 : Script :=
  (.hubcapCut (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4 (.one 8 4 (.two 0 2 8 (.two 1 3 8 .nil)))))))
    [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 332) (.node (.hole 333) (.node (.hole
    334) (.node (.hole 335) (.node (.hole 336) (.node (.hole 337) (.node (.hole 338) (.node (.hole
    339) (.node (.hole 340) (.node (.hole 341) (.node (.hole 342) (.hole 343))))))))))))])

theorem hole244_ok :
    checkScript theRedpart theDruleFork [] c2holes goal244.1 goal244.2.1 goal244.2.2 hole244 =
      true := by
  decide +kernel

/-- Goal of hole 245 of the hub size 9 presentation. -/
def goal245 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 245 of the hub size 9 presentation. -/
def hole245 : Script :=
  (.hubcapCut (.one 6 0 (.one 7 4 (.one 8 4 (.two 0 4 8 (.two 1 3 8 (.two 2 5 6 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, (.node (.hole 344) (.node (.hole 345) (.node (.hole 346) (.node (.hole
    347) (.node (.hole 348) (.node (.hole 349) (.node (.hole 350) (.node (.hole 351) (.node (.hole
    352) (.node (.hole 353) (.node (.hole 354) (.hole 355)))))))))))), .leaf])

theorem hole245_ok :
    checkScript theRedpart theDruleFork [] c2holes goal245.1 goal245.2.1 goal245.2.2 hole245 =
      true := by
  decide +kernel

/-- Goal of hole 246 of the hub size 9 presentation. -/
def goal246 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 246 of the hub size 9 presentation. -/
def hole246 : Script :=
  (.hubcap (.one 2 3 (.one 3 5 (.one 8 4 (.two 0 1 5 (.two 4 7 7 (.two 5 6 6 .nil)))))))

theorem hole246_ok :
    checkScript theRedpart theDruleFork [] c2holes goal246.1 goal246.2.1 goal246.2.2 hole246 =
      true := by
  decide +kernel

/-- Goal of hole 247 of the hub size 9 presentation. -/
def goal247 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 247 of the hub size 9 presentation. -/
def hole247 : Script :=
  (.split .spoke 5 6 false false (.hubcap (.one 2 4 (.one 4 3 (.one 7 4 (.two 0 1 6 (.two 3 8 8
    (.two 5 6 5 .nil))))))) (.hubcap (.two 0 1 6 (.two 5 6 6 (.two 2 4 7 (.two 2 8 7 (.two 3 7 8
    (.two 3 8 8 (.two 4 7 7 .nil)))))))))

theorem hole247_ok :
    checkScript theRedpart theDruleFork [] c2holes goal247.1 goal247.2.1 goal247.2.2 hole247 =
      true := by
  decide +kernel

/-- Goal of hole 248 of the hub size 9 presentation. -/
def goal248 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 248 of the hub size 9 presentation. -/
def hole248 : Script :=
  .reducible

theorem hole248_ok :
    checkScript theRedpart theDruleFork [] c2holes goal248.1 goal248.2.1 goal248.2.2 hole248 =
      true := by
  decide +kernel

/-- Goal of hole 249 of the hub size 9 presentation. -/
def goal249 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 249 of the hub size 9 presentation. -/
def hole249 : Script :=
  .reducible

theorem hole249_ok :
    checkScript theRedpart theDruleFork [] c2holes goal249.1 goal249.2.1 goal249.2.2 hole249 =
      true := by
  decide +kernel

/-- Goal of hole 250 of the hub size 9 presentation. -/
def goal250 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 250 of the hub size 9 presentation. -/
def hole250 : Script :=
  (.hubcap (.one 7 4 (.one 8 4 (.two 3 5 8 (.two 4 6 6 (.two 0 1 6 (.two 0 2 6 (.two 1 2 5
    .nil))))))))

theorem hole250_ok :
    checkScript theRedpart theDruleFork [] c2holes goal250.1 goal250.2.1 goal250.2.2 hole250 =
      true := by
  decide +kernel

/-- Goal of hole 251 of the hub size 9 presentation. -/
def goal251 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr55 .pr55 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 251 of the hub size 9 presentation. -/
def hole251 : Script :=
  (.split .spoke 5 6 true false (.hubcap (.one 7 4 (.one 8 4 (.two 3 5 7 (.two 4 6 6 (.two 0 1 6
    (.two 0 2 6 (.two 1 2 7 .nil)))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 3 (.one 3
    5 (.one 4 3 (.one 7 4 (.one 8 4 (.two 1 2 7 (.two 5 6 4 .nil)))))))) (.split .hat 3 5 false
    false (.hubcap (.one 0 3 (.one 3 4 (.one 4 3 (.one 7 4 (.one 8 4 (.two 1 2 6 (.two 5 6 6
    .nil)))))))) (.split .fan1 3 5 true false .reducible (.split .spoke 0 6 true false (.hubcap
    (.one 2 3 (.one 3 5 (.one 4 3 (.one 7 4 (.one 8 4 (.two 0 1 5 (.two 5 6 6 .nil)))))))) (.split
    .spoke 1 6 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 3 (.one 3 5 (.one 4 3 (.one 7 4
    (.one 8 4 (.two 5 6 6 .nil))))))))) (.split .fan1 1 5 true false .reducible (.split .hat 1 5
    false false (.hubcap (.one 0 1 (.one 1 3 (.one 2 4 (.one 3 5 (.one 4 3 (.one 7 4 (.one 8 4
    (.two 5 6 6 .nil))))))))) (.split .fan1 1 6 true false .reducible (.split .hat 4 5 false false
    (.hubcap (.one 0 2 (.one 1 3 (.one 2 4 (.one 3 4 (.one 4 2 (.one 5 4 (.one 6 3 (.one 7 4 (.one
    8 4 .nil)))))))))) (.hubcap (.one 0 2 (.one 1 3 (.one 2 4 (.one 3 5 (.one 4 3 (.one 5 1 (.one 6
    3 (.one 7 4 (.one 8 4 .nil))))))))))))))))))))

theorem hole251_ok :
    checkScript theRedpart theDruleFork [] c2holes goal251.1 goal251.2.1 goal251.2.2 hole251 =
      true := by
  decide +kernel

/-- Goal of hole 252 of the hub size 9 presentation. -/
def goal252 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 252 of the hub size 9 presentation. -/
def hole252 : Script :=
  (.hubcap (.one 2 3 (.one 3 2 (.one 4 3 (.one 7 4 (.one 8 4 (.two 0 1 6 (.two 5 6 8 .nil))))))))

theorem hole252_ok :
    checkScript theRedpart theDruleFork [] c2holes goal252.1 goal252.2.1 goal252.2.2 hole252 =
      true := by
  decide +kernel

/-- Goal of hole 253 of the hub size 9 presentation. -/
def goal253 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 253 of the hub size 9 presentation. -/
def hole253 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 3 2 (.one 4 3 (.one 7
    4 (.one 8 4 (.two 5 6 8 .nil))))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 5 (.one 1
    4 (.one 2 3 (.one 3 2 (.one 4 2 (.one 5 4 (.one 8 4 (.two 6 7 6 .nil))))))))) (.split .spoke 6
    6 false false (.hubcap (.one 2 3 (.one 3 2 (.one 4 3 (.one 5 3 (.one 8 4 (.two 0 1 8 (.two 6 7
    7 .nil)))))))) (.hubcap (.one 2 3 (.one 3 2 (.one 4 3 (.one 7 4 (.one 8 4 (.two 0 1 7 (.two 5 6
    7 .nil)))))))))))

theorem hole253_ok :
    checkScript theRedpart theDruleFork [] c2holes goal253.1 goal253.2.1 goal253.2.2 hole253 =
      true := by
  decide +kernel

/-- The goals of the holes of part 6. -/
def part6Holes : List ScriptGoal :=
  [goal211, goal212, goal213, goal214, goal215, goal216, goal217, goal218, goal219, goal220,
    goal221, goal222, goal223, goal224, goal225, goal226, goal227, goal228, goal229, goal230,
    goal231, goal232, goal233, goal234, goal235, goal236, goal237, goal238, goal239, goal240,
    goal241, goal242, goal243, goal244, goal245, goal246, goal247, goal248, goal249, goal250,
    goal251, goal252, goal253]

theorem part6Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part6Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole211_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole212_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole213_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole214_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole215_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole216_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole217_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole218_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole219_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole220_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole221_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole222_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole223_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole224_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole225_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole226_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole227_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole228_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole229_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole230_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole231_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole232_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole233_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole234_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole235_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole236_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole237_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole238_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole239_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole240_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole241_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole242_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole243_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole244_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole245_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole246_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole247_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole248_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole249_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole250_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole251_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole252_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole253_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present9
