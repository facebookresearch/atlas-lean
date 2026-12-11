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
# Presentation for hub size 9, part 7

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): subtrees of the presentation script for hub size 9, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Goal of hole 254 of the hub size 9 presentation. -/
def goal254 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 254 of the hub size 9 presentation. -/
def hole254 : Script :=
  (.hubcap (.one 2 2 (.one 3 4 (.one 4 3 (.one 7 4 (.one 8 4 (.two 0 1 6 (.two 5 6 7 .nil))))))))

theorem hole254_ok :
    checkScript theRedpart theDruleFork [] c2holes goal254.1 goal254.2.1 goal254.2.2 hole254 =
      true := by
  decide +kernel

/-- Goal of hole 255 of the hub size 9 presentation. -/
def goal255 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 255 of the hub size 9 presentation. -/
def hole255 : Script :=
  (.hubcap (.one 2 3 (.one 3 4 (.one 4 2 (.one 7 4 (.one 8 4 (.two 0 1 7 (.two 5 6 6 .nil))))))))

theorem hole255_ok :
    checkScript theRedpart theDruleFork [] c2holes goal255.1 goal255.2.1 goal255.2.2 hole255 =
      true := by
  decide +kernel

/-- Goal of hole 256 of the hub size 9 presentation. -/
def goal256 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 256 of the hub size 9 presentation. -/
def hole256 : Script :=
  (.split .spoke 6 6 true false (.hubcap (.one 2 3 (.one 3 3 (.one 4 3 (.one 7 4 (.one 8 4 (.two 0
    1 6 (.two 5 6 7 .nil)))))))) (.split .spoke 0 6 false false (.hubcap (.one 2 3 (.one 3 4 (.one
    4 3 (.one 5 3 (.one 8 4 (.two 0 1 6 (.two 6 7 7 .nil)))))))) (.hubcap (.one 2 3 (.one 3 3 (.one
    4 3 (.one 5 3 (.one 8 4 (.two 0 1 7 (.two 6 7 7 .nil))))))))))

theorem hole256_ok :
    checkScript theRedpart theDruleFork [] c2holes goal256.1 goal256.2.1 goal256.2.2 hole256 =
      true := by
  decide +kernel

/-- Goal of hole 257 of the hub size 9 presentation. -/
def goal257 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 257 of the hub size 9 presentation. -/
def hole257 : Script :=
  (.hubcap (.one 0 0 (.one 1 2 (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 4 (.two 2 3 7
    .nil)))))))))

theorem hole257_ok :
    checkScript theRedpart theDruleFork [] c2holes goal257.1 goal257.2.1 goal257.2.2 hole257 =
      true := by
  decide +kernel

/-- Goal of hole 258 of the hub size 9 presentation. -/
def goal258 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 258 of the hub size 9 presentation. -/
def hole258 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8
    4 .nil))))))))))

theorem hole258_ok :
    checkScript theRedpart theDruleFork [] c2holes goal258.1 goal258.2.1 goal258.2.2 hole258 =
      true := by
  decide +kernel

/-- Goal of hole 259 of the hub size 9 presentation. -/
def goal259 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 259 of the hub size 9 presentation. -/
def hole259 : Script :=
  (.hubcap (.one 0 4 (.one 1 2 (.one 2 0 (.one 3 3 (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8
    4 .nil))))))))))

theorem hole259_ok :
    checkScript theRedpart theDruleFork [] c2holes goal259.1 goal259.2.1 goal259.2.2 hole259 =
      true := by
  decide +kernel

/-- Goal of hole 260 of the hub size 9 presentation. -/
def goal260 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 260 of the hub size 9 presentation. -/
def hole260 : Script :=
  (.hubcap (.one 0 4 (.one 3 0 (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 4 (.two 1 2 5
    .nil)))))))))

theorem hole260_ok :
    checkScript theRedpart theDruleFork [] c2holes goal260.1 goal260.2.1 goal260.2.2 hole260 =
      true := by
  decide +kernel

/-- Goal of hole 261 of the hub size 9 presentation. -/
def goal261 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 261 of the hub size 9 presentation. -/
def hole261 : Script :=
  (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.one 3 4 (.one 4 3 (.one 5 0 (.one 6 3 (.one 7 4 (.one 8
    4 .nil))))))))))

theorem hole261_ok :
    checkScript theRedpart theDruleFork [] c2holes goal261.1 goal261.2.1 goal261.2.2 hole261 =
      true := by
  decide +kernel

/-- Goal of hole 262 of the hub size 9 presentation. -/
def goal262 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 262 of the hub size 9 presentation. -/
def hole262 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 0 (.one 7 4 (.one 8 4 (.two 1 2 6
    .nil)))))))))

theorem hole262_ok :
    checkScript theRedpart theDruleFork [] c2holes goal262.1 goal262.2.1 goal262.2.2 hole262 =
      true := by
  decide +kernel

/-- Goal of hole 263 of the hub size 9 presentation. -/
def goal263 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr77 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 263 of the hub size 9 presentation. -/
def hole263 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 4 3 (.one 7 4 (.one 8 4 (.two 1 2 6 (.two 5 6 5 .nil))))))))

theorem hole263_ok :
    checkScript theRedpart theDruleFork [] c2holes goal263.1 goal263.2.1 goal263.2.2 hole263 =
      true := by
  decide +kernel

/-- Goal of hole 264 of the hub size 9 presentation. -/
def goal264 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 264 of the hub size 9 presentation. -/
def hole264 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 1 (.one 7 3 (.one 8 4 (.two 1 2 6
    .nil)))))))))

theorem hole264_ok :
    checkScript theRedpart theDruleFork [] c2holes goal264.1 goal264.2.1 goal264.2.2 hole264 =
      true := by
  decide +kernel

/-- Goal of hole 265 of the hub size 9 presentation. -/
def goal265 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 265 of the hub size 9 presentation. -/
def hole265 : Script :=
  (.hubcap (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 3 (.one 8 3 (.two 0 1 5 (.two 2 3 7 .nil))))))))

theorem hole265_ok :
    checkScript theRedpart theDruleFork [] c2holes goal265.1 goal265.2.1 goal265.2.2 hole265 =
      true := by
  decide +kernel

/-- Goal of hole 266 of the hub size 9 presentation. -/
def goal266 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 266 of the hub size 9 presentation. -/
def hole266 : Script :=
  (.hubcap (.one 0 2 (.one 1 4 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 3 (.one 8 4 (.two 2 3 5
    .nil)))))))))

theorem hole266_ok :
    checkScript theRedpart theDruleFork [] c2holes goal266.1 goal266.2.1 goal266.2.2 hole266 =
      true := by
  decide +kernel

/-- Goal of hole 267 of the hub size 9 presentation. -/
def goal267 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 267 of the hub size 9 presentation. -/
def hole267 : Script :=
  (.hubcap (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 3 (.one 8 4 (.two 0 1 5 (.two 2 3 6 .nil))))))))

theorem hole267_ok :
    checkScript theRedpart theDruleFork [] c2holes goal267.1 goal267.2.1 goal267.2.2 hole267 =
      true := by
  decide +kernel

/-- Goal of hole 268 of the hub size 9 presentation. -/
def goal268 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 268 of the hub size 9 presentation. -/
def hole268 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 2 2 (.one 5 4 (.one 6 4 (.one 7 3 (.one 8 4 (.two 0
    1 6 (.two 3 4 7 .nil)))))))) (.split .spoke 5 5 false false (.hubcap (.one 4 4 (.one 7 3 (.one
    8 4 (.two 0 1 6 (.two 2 3 7 (.two 5 6 6 .nil))))))) (.split .hat 1 6 false false (.hubcap (.one
    0 2 (.one 1 2 (.one 2 4 (.one 3 4 (.one 4 4 (.one 5 4 (.one 7 3 (.two 6 8 7 .nil)))))))))
    (.split .hat 2 6 false false (.hubcap (.one 0 4 (.one 1 2 (.one 2 2 (.one 3 4 (.one 4 4 (.one 5
    4 (.one 7 3 (.two 6 8 7 .nil))))))))) (.split .hat 3 5 false false (.hubcap (.one 4 4 (.one 5 4
    (.one 7 3 (.two 0 1 6 (.two 2 3 6 (.two 6 8 7 .nil))))))) (.split .hat 1 5 false false (.hubcap
    (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 4 (.one 7 3 (.two 0 1 5 (.two 6 8 7 .nil)))))))) (.split
    .hat 2 5 true false (.hubcap (.one 0 3 (.one 1 3 (.one 4 4 (.one 5 4 (.one 7 3 (.two 2 3 6
    (.two 6 8 7 .nil)))))))) (.split .hat 4 6 false false (.hubcap (.one 0 4 (.one 1 3 (.one 4 4
    (.one 5 4 (.one 7 3 (.two 2 3 5 (.two 6 8 7 .nil)))))))) (.hubcap (.one 0 4 (.one 3 4 (.one 4 4
    (.one 5 4 (.one 7 3 (.two 1 2 4 (.two 6 8 7 .nil))))))))))))))))

theorem hole268_ok :
    checkScript theRedpart theDruleFork [] c2holes goal268.1 goal268.2.1 goal268.2.2 hole268 =
      true := by
  decide +kernel

/-- Goal of hole 269 of the hub size 9 presentation. -/
def goal269 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 269 of the hub size 9 presentation. -/
def hole269 : Script :=
  (.hubcap (.one 4 3 (.one 7 4 (.one 8 4 (.two 0 1 6 (.two 2 3 6 (.two 5 6 7 .nil)))))))

theorem hole269_ok :
    checkScript theRedpart theDruleFork [] c2holes goal269.1 goal269.2.1 goal269.2.2 hole269 =
      true := by
  decide +kernel

/-- Goal of hole 270 of the hub size 9 presentation. -/
def goal270 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 270 of the hub size 9 presentation. -/
def hole270 : Script :=
  (.hubcap (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 3 (.two 0 1 4 (.two 2 3 6 .nil))))))))

theorem hole270_ok :
    checkScript theRedpart theDruleFork [] c2holes goal270.1 goal270.2.1 goal270.2.2 hole270 =
      true := by
  decide +kernel

/-- Goal of hole 271 of the hub size 9 presentation. -/
def goal271 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Part of a presentation script. -/
def hole271_0 : Script :=
  (.split .hat 7 5 false false (.hubcap (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 3 (.one 8 3 (.two 0 1
    5 (.two 2 3 6 .nil)))))))) (.hubcap (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 3 (.two 0 1
    4 (.two 2 3 6 .nil)))))))))

/-- Hole 271 of the hub size 9 presentation. -/
def hole271 : Script :=
  (.split .spoke 1 6 false false (.hubcap (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 3 (.two 0
    1 6 (.two 2 3 4 .nil)))))))) (.split .spoke 3 6 false false (.hubcap (.one 2 2 (.one 5 4 (.one
    6 5 (.one 7 4 (.one 8 3 (.two 0 1 5 (.two 3 4 7 .nil)))))))) (.split .hat 3 5 true false
    .reducible (.split .hat 4 5 true false .reducible (.split .hat 1 6 false false (.hubcap (.one 0
    2 (.one 1 2 (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 3 (.two 2 3 6 .nil))))))))) (.split
    .hat 1 5 true false (.hubcap (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 3 (.two 0 3 7
    (.two 1 2 3 .nil)))))))) (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 2
    (.one 3 3 (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 3 .nil)))))))))) (.split .hat 3 6
    false false (.hubcap (.one 2 2 (.one 3 3 (.one 4 4 (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 3
    (.two 0 1 5 .nil))))))))) (.split .hat 4 6 false false (.hubcap (.one 2 2 (.one 3 3 (.one 4 4
    (.one 5 4 (.one 6 5 (.one 7 4 (.one 8 3 (.two 0 1 5 .nil))))))))) (.split .fan1 3 5 true false
    .reducible (.split .spoke 0 6 false false (.hubcap (.one 0 3 (.one 5 4 (.one 6 5 (.one 7 4
    (.one 8 3 (.two 1 4 5 (.two 2 3 6 .nil)))))))) (.split .hat 0 5 true false .reducible (.split
    .hat 5 5 false false (.hubcap (.one 0 4 (.one 1 3 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 4 (.one
    8 3 (.two 2 3 5 .nil))))))))) (.split .hat 6 5 true false .reducible (.split .fan1 2 5 true
    false .reducible (.split .hat 6 6 false false (.hubcap (.one 0 4 (.one 1 2 (.one 4 4 (.one 5 4
    (.one 6 3 (.one 7 4 (.one 8 3 (.two 2 3 6 .nil))))))))) (.split .fan1 6 5 true false .reducible
    hole271_0)))))))))))))))))

theorem hole271_ok :
    checkScript theRedpart theDruleFork [] c2holes goal271.1 goal271.2.1 goal271.2.2 hole271 =
      true := by
  decide +kernel

/-- Goal of hole 272 of the hub size 9 presentation. -/
def goal272 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr57 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 272 of the hub size 9 presentation. -/
def hole272 : Script :=
  .reducible

theorem hole272_ok :
    checkScript theRedpart theDruleFork [] c2holes goal272.1 goal272.2.1 goal272.2.2 hole272 =
      true := by
  decide +kernel

/-- Goal of hole 273 of the hub size 9 presentation. -/
def goal273 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr57 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 273 of the hub size 9 presentation. -/
def hole273 : Script :=
  .reducible

theorem hole273_ok :
    checkScript theRedpart theDruleFork [] c2holes goal273.1 goal273.2.1 goal273.2.2 hole273 =
      true := by
  decide +kernel

/-- Goal of hole 274 of the hub size 9 presentation. -/
def goal274 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr57 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 274 of the hub size 9 presentation. -/
def hole274 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 4 4 (.one 7 4 (.one 8 4 (.two 1 2 6 (.two 5 6 4 .nil))))))))

theorem hole274_ok :
    checkScript theRedpart theDruleFork [] c2holes goal274.1 goal274.2.1 goal274.2.2 hole274 =
      true := by
  decide +kernel

/-- Goal of hole 275 of the hub size 9 presentation. -/
def goal275 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr57 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 275 of the hub size 9 presentation. -/
def hole275 : Script :=
  (.hubcap (.one 5 4 (.one 7 4 (.one 8 4 (.two 0 1 5 (.two 2 3 5 (.two 4 6 8 .nil)))))))

theorem hole275_ok :
    checkScript theRedpart theDruleFork [] c2holes goal275.1 goal275.2.1 goal275.2.2 hole275 =
      true := by
  decide +kernel

/-- Goal of hole 276 of the hub size 9 presentation. -/
def goal276 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr79 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr79 (.cons .pr77 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr57 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 276 of the hub size 9 presentation. -/
def hole276 : Script :=
  (.hubcap (.one 0 1 (.one 1 4 (.one 5 4 (.one 7 4 (.one 8 4 (.two 2 3 5 (.two 4 6 8 .nil))))))))

theorem hole276_ok :
    checkScript theRedpart theDruleFork [] c2holes goal276.1 goal276.2.1 goal276.2.2 hole276 =
      true := by
  decide +kernel

/-- Goal of hole 277 of the hub size 9 presentation. -/
def goal277 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr79 (.cons .pr66 .pr59 (.cons .pr77 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr57 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 277 of the hub size 9 presentation. -/
def hole277 : Script :=
  (.hubcap (.one 5 4 (.one 7 4 (.one 8 4 (.two 0 1 4 (.two 2 3 6 (.two 4 6 8 .nil)))))))

theorem hole277_ok :
    checkScript theRedpart theDruleFork [] c2holes goal277.1 goal277.2.1 goal277.2.2 hole277 =
      true := by
  decide +kernel

/-- Goal of hole 278 of the hub size 9 presentation. -/
def goal278 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    (.cons .pr57 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 278 of the hub size 9 presentation. -/
def hole278 : Script :=
  (.hubcap (.one 5 4 (.one 7 4 (.one 8 4 (.two 0 1 5 (.two 2 3 5 (.two 4 6 8 .nil)))))))

theorem hole278_ok :
    checkScript theRedpart theDruleFork [] c2holes goal278.1 goal278.2.1 goal278.2.2 hole278 =
      true := by
  decide +kernel

/-- Goal of hole 279 of the hub size 9 presentation. -/
def goal279 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 279 of the hub size 9 presentation. -/
def hole279 : Script :=
  (.hubcap (.one 0 3 (.one 1 3 (.one 4 3 (.one 7 4 (.one 8 4 (.two 2 3 7 (.two 5 6 6 .nil))))))))

theorem hole279_ok :
    checkScript theRedpart theDruleFork [] c2holes goal279.1 goal279.2.1 goal279.2.2 hole279 =
      true := by
  decide +kernel

/-- Goal of hole 280 of the hub size 9 presentation. -/
def goal280 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 280 of the hub size 9 presentation. -/
def hole280 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 4 4 (.one 7 4 (.one 8 4 (.two 0 1 4 (.two 2 3 7
    (.two 5 6 7 .nil))))))) (.split .spoke 5 5 false false (.hubcap (.one 0 3 (.one 1 3 (.one 4 4
    (.one 7 4 (.one 8 4 (.two 2 3 7 (.two 5 6 5 .nil)))))))) (.split .hat 5 5 false false (.similar
    0 5 true) (.split .hat 4 5 true false .reducible (.split .hat 6 5 true false .reducible
    (.hubcap (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 2 (.one 7 4 (.one 8 4 (.two 0 1 5
    .nil))))))))))))))

theorem hole280_ok :
    checkScript theRedpart theDruleFork [] c2holes goal280.1 goal280.2.1 goal280.2.2 hole280 =
      true := by
  decide +kernel

/-- Goal of hole 281 of the hub size 9 presentation. -/
def goal281 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr79 (.cons .pr66 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 281 of the hub size 9 presentation. -/
def hole281 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 5 4 (.one 7 4 (.one 8 4 (.two 0 1 4 (.two 2 3 6
    (.two 4 6 8 .nil))))))) (.split .spoke 5 5 false false (.hubcap (.one 0 3 (.one 1 3 (.one 4 3
    (.one 7 4 (.one 8 4 (.two 2 3 6 (.two 5 6 7 .nil)))))))) (.hubcap (.one 5 4 (.one 7 4 (.one 8 4
    (.two 0 1 4 (.two 2 3 6 (.two 4 6 8 .nil)))))))))

theorem hole281_ok :
    checkScript theRedpart theDruleFork [] c2holes goal281.1 goal281.2.1 goal281.2.2 hole281 =
      true := by
  decide +kernel

/-- Goal of hole 282 of the hub size 9 presentation. -/
def goal282 : ScriptGoal :=
  ([(.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr66 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 282 of the hub size 9 presentation. -/
def hole282 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 4 3 (.one 7 4 (.one 8 4 (.two 1 2 5 (.two 5 6 6 .nil))))))))

theorem hole282_ok :
    checkScript theRedpart theDruleFork [] c2holes goal282.1 goal282.2.1 goal282.2.2 hole282 =
      true := by
  decide +kernel

/-- Goal of hole 283 of the hub size 9 presentation. -/
def goal283 : ScriptGoal :=
  ([(.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr67 .pr66 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 283 of the hub size 9 presentation. -/
def hole283 : Script :=
  (.split .spoke 0 6 false false (.hubcap (.one 4 4 (.one 7 4 (.one 8 4 (.two 0 1 4 (.two 2 3 7
    (.two 5 6 7 .nil))))))) (.split .fan1 0 5 true false .reducible (.split .spoke 1 6 false false
    (.hubcap (.one 0 3 (.one 1 3 (.one 4 4 (.one 7 4 (.one 8 4 (.two 2 3 5 (.two 5 6 7 .nil))))))))
    (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 1 1 (.one 4 4 (.one 7 4 (.one 8 4 (.two
    2 3 6 (.two 5 6 7 .nil)))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 4 (.one 7 4
    (.one 8 4 (.two 1 2 4 (.two 3 4 7 (.two 5 6 7 .nil))))))) (.split .spoke 5 5 false false
    (.hubcap (.one 0 4 (.one 3 4 (.one 4 4 (.one 7 4 (.one 8 4 (.two 1 2 5 (.two 5 6 5 .nil))))))))
    (.split .hat 4 6 false false (.similar 0 5 true) (.split .hat 5 5 false false (.similar 1 5
    true) (.split .hat 4 5 true false .reducible (.split .hat 6 5 true false .reducible (.split
    .fan1 3 5 true false .reducible (.hubcap (.one 0 4 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 2
    (.one 7 4 (.one 8 4 (.two 1 2 4 .nil))))))))))))))))))))

theorem hole283_ok :
    checkScript theRedpart theDruleFork [] c2holes goal283.1 goal283.2.1 goal283.2.2 hole283 =
      true := by
  decide +kernel

/-- Goal of hole 284 of the hub size 9 presentation. -/
def goal284 : ScriptGoal :=
  ([(.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr77 .pr66 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 284 of the hub size 9 presentation. -/
def hole284 : Script :=
  (.hubcap (.one 5 4 (.one 7 4 (.one 8 4 (.two 0 1 4 (.two 2 3 6 (.two 4 6 8 .nil)))))))

theorem hole284_ok :
    checkScript theRedpart theDruleFork [] c2holes goal284.1 goal284.2.1 goal284.2.2 hole284 =
      true := by
  decide +kernel

/-- Goal of hole 285 of the hub size 9 presentation. -/
def goal285 : ScriptGoal :=
  ([(.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr66 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr56 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55 .nil))))))))))

/-- Hole 285 of the hub size 9 presentation. -/
def hole285 : Script :=
  (.split .fan1 0 5 true false .reducible (.split .spoke 5 5 false false .reducible (.split .hat 4
    6 false false (.similar 0 5 true) (.split .hat 5 5 false false (.similar 1 5 true) (.split .hat
    4 5 true false .reducible (.split .hat 6 5 true false .reducible (.split .spoke 3 6 false false
    (.hubcap (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 4 (.two 0 1 6 (.two 2 3 4 .nil))))))))
    (.split .fan1 3 5 true false .reducible (.split .hat 2 5 false false (.hubcap (.one 0 3 (.one 1
    2 (.one 2 2 (.one 3 3 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 4 .nil)))))))))) (.split
    .fan1 6 5 true false (.hubcap (.one 0 4 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 2 (.one 7 4 (.one
    8 4 (.two 1 2 4 .nil))))))))) (.split .hat 1 5 true true (.split .spoke 1 6 true false
    .reducible (.split .fan1 0 6 true false .reducible (.split .spoke 2 6 false false (.hubcap
    (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 3 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 4
    .nil)))))))))) (.hubcap (.one 0 3 (.one 1 3 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 4
    (.two 2 3 4 .nil)))))))))))) (.split .hat 3 5 true false (.similar 0 5 true) (.split .spoke 1 6
    false false (.hubcap (.one 0 3 (.one 1 2 (.one 2 1 (.one 3 4 (.one 4 4 (.one 5 4 (.one 6 4
    (.one 7 4 (.one 8 4 .nil)))))))))) (.split .spoke 2 6 false false (.hubcap (.one 0 4 (.one 1 1
    (.one 2 2 (.one 3 3 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 4 .nil)))))))))) (.split
    .hat 1 6 false false (.hubcap (.one 0 3 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 4 (.two
    1 2 4 (.two 1 3 5 (.two 2 3 6 .nil)))))))))) (.split .fan1 1 5 true false .reducible (.split
    .hat 3 6 false false (.hubcap (.one 2 1 (.one 3 3 (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.one
    8 4 (.two 0 1 6 .nil))))))))) (.hubcap (.one 4 4 (.one 5 4 (.one 6 4 (.one 7 4 (.one 8 4 (.two
    0 1 5 (.two 2 3 5 .nil)))))))))))))))))))))))))

theorem hole285_ok :
    checkScript theRedpart theDruleFork [] c2holes goal285.1 goal285.2.1 goal285.2.2 hole285 =
      true := by
  decide +kernel

/-- Goal of hole 286 of the hub size 9 presentation. -/
def goal286 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 286 of the hub size 9 presentation. -/
def hole286 : Script :=
  (.similar 0 2 true)

theorem hole286_ok :
    checkScript theRedpart theDruleFork [] c2holes goal286.1 goal286.2.1 goal286.2.2 hole286 =
      true := by
  decide +kernel

/-- Goal of hole 287 of the hub size 9 presentation. -/
def goal287 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 287 of the hub size 9 presentation. -/
def hole287 : Script :=
  (.hubcapCut (.one 3 4 (.one 5 0 (.one 6 3 (.one 7 4 (.one 8 4 (.two 0 2 9 (.two 1 4 6 .nil)))))))
    [.leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 356) (.node (.hole 357) (.node (.hole 358)
    (.node (.hole 359) (.node (.hole 360) (.node (.hole 361) (.node (.hole 362) (.node (.hole 363)
    (.node (.hole 364) (.node (.hole 365) (.node (.hole 366) (.node (.hole 367) (.node (.hole 368)
    (.node (.hole 369) (.node (.hole 370) (.node (.hole 371) (.node (.hole 372) (.node (.hole 373)
    (.node (.hole 374) (.node (.hole 375) (.node (.hole 376) (.hole 377)))))))))))))))))))))),
    .leaf])

theorem hole287_ok :
    checkScript theRedpart theDruleFork [] c2holes goal287.1 goal287.2.1 goal287.2.2 hole287 =
      true := by
  decide +kernel

/-- Goal of hole 288 of the hub size 9 presentation. -/
def goal288 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 288 of the hub size 9 presentation. -/
def hole288 : Script :=
  (.hubcapCut (.one 0 5 (.one 1 3 (.one 2 0 (.one 3 3 (.one 4 5 (.one 7 4 (.one 8 4 (.two 5 6 6
    .nil)))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 378) (.node (.hole
    379) (.node (.hole 380) (.node (.hole 381) (.node (.hole 382) (.node (.hole 383) (.hole
    384)))))))])

theorem hole288_ok :
    checkScript theRedpart theDruleFork [] c2holes goal288.1 goal288.2.1 goal288.2.2 hole288 =
      true := by
  decide +kernel

/-- Goal of hole 289 of the hub size 9 presentation. -/
def goal289 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 289 of the hub size 9 presentation. -/
def hole289 : Script :=
  (.hubcapCut (.one 0 5 (.one 1 4 (.one 2 3 (.one 3 0 (.one 4 3 (.one 7 4 (.one 8 4 (.two 5 6 6
    .nil)))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf])

theorem hole289_ok :
    checkScript theRedpart theDruleFork [] c2holes goal289.1 goal289.2.1 goal289.2.2 hole289 =
      true := by
  decide +kernel

/-- Goal of hole 290 of the hub size 9 presentation. -/
def goal290 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr89 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 290 of the hub size 9 presentation. -/
def hole290 : Script :=
  (.hubcap (.one 0 5 (.one 1 4 (.one 2 4 (.one 3 2 (.one 4 2 (.one 7 4 (.one 8 4 (.two 5 6 5
    .nil)))))))))

theorem hole290_ok :
    checkScript theRedpart theDruleFork [] c2holes goal290.1 goal290.2.1 goal290.2.2 hole290 =
      true := by
  decide +kernel

/-- Goal of hole 291 of the hub size 9 presentation. -/
def goal291 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr77 .pr59
    (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 291 of the hub size 9 presentation. -/
def hole291 : Script :=
  (.hubcap (.one 0 5 (.one 2 4 (.one 3 2 (.one 4 4 (.one 8 4 (.two 1 7 7 (.two 5 6 4 .nil))))))))

theorem hole291_ok :
    checkScript theRedpart theDruleFork [] c2holes goal291.1 goal291.2.1 goal291.2.2 hole291 =
      true := by
  decide +kernel

/-- Goal of hole 292 of the hub size 9 presentation. -/
def goal292 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr66 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 292 of the hub size 9 presentation. -/
def hole292 : Script :=
  (.hubcap (.one 0 5 (.one 5 3 (.one 6 0 (.one 7 3 (.one 8 4 (.two 1 4 8 (.two 2 3 7 .nil))))))))

theorem hole292_ok :
    checkScript theRedpart theDruleFork [] c2holes goal292.1 goal292.2.1 goal292.2.2 hole292 =
      true := by
  decide +kernel

/-- Goal of hole 293 of the hub size 9 presentation. -/
def goal293 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr57 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr69 .nil))))))))))

/-- Hole 293 of the hub size 9 presentation. -/
def hole293 : Script :=
  (.hubcap (.one 0 5 (.one 1 3 (.one 2 2 (.one 3 3 (.one 8 4 (.two 4 7 7 (.two 5 6 6 .nil))))))))

theorem hole293_ok :
    checkScript theRedpart theDruleFork [] c2holes goal293.1 goal293.2.1 goal293.2.2 hole293 =
      true := by
  decide +kernel

/-- The goals of the holes of part 7. -/
def part7Holes : List ScriptGoal :=
  [goal254, goal255, goal256, goal257, goal258, goal259, goal260, goal261, goal262, goal263,
    goal264, goal265, goal266, goal267, goal268, goal269, goal270, goal271, goal272, goal273,
    goal274, goal275, goal276, goal277, goal278, goal279, goal280, goal281, goal282, goal283,
    goal284, goal285, goal286, goal287, goal288, goal289, goal290, goal291, goal292, goal293]

theorem part7Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part7Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole254_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole255_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole256_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole257_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole258_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole259_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole260_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole261_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole262_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole263_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole264_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole265_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole266_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole267_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole268_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole269_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole270_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole271_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole272_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole273_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole274_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole275_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole276_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole277_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole278_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole279_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole280_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole281_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole282_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole283_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole284_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole285_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole286_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole287_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole288_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole289_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole290_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole291_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole292_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole293_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present9
