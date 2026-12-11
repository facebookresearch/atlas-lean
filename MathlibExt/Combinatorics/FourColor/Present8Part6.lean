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
# Presentation for hub size 8, part 6

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the presentation script for hub size 8, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Goal of hole 210 of the hub size 8 presentation. -/
def goal210 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr69 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 210 of the hub size 8 presentation. -/
def hole210 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 0 1 (.one 1 3 (.one 6 4 (.one 7 4 (.two 2 3 5 (.two
    4 5 3 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 1 (.one 1 2 (.one 2 3 (.one 6 4
    (.one 7 4 (.two 3 4 4 (.two 3 5 5 (.two 4 5 4 .nil))))))))) (.split .fan1 2 5 true false
    .reducible (.split .hat 3 6 false false (.hubcap (.one 0 0 (.one 1 3 (.one 2 3 (.one 3 2 (.one
    6 4 (.one 7 4 (.two 4 5 4 .nil)))))))) (.split .hat 4 6 false false (.hubcap (.one 0 0 (.one 1
    3 (.one 2 4 (.one 3 2 (.one 4 0 (.one 5 3 (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 4 5
    false false (.hubcap (.one 0 0 (.one 1 3 (.one 2 4 (.one 5 2 (.one 6 4 (.one 7 4 (.two 3 4 3
    .nil)))))))) (.split .hat 3 5 true false (.hubcap (.one 0 0 (.one 1 3 (.one 2 4 (.one 4 1 (.one
    6 4 (.one 7 4 (.two 3 5 4 .nil)))))))) (.split .hat 1 5 true false (.hubcap (.one 0 0 (.one 1 3
    (.one 2 3 (.one 4 1 (.one 6 4 (.one 7 4 (.two 3 5 5 .nil)))))))) (.split .hat 5 6 false false
    (.hubcap (.one 0 0 (.one 1 3 (.one 4 2 (.one 5 1 (.one 6 4 (.one 7 4 (.two 2 3 6 .nil))))))))
    (.split .hat 5 5 true false (.hubcap (.one 0 0 (.one 1 3 (.one 4 2 (.one 5 2 (.one 6 4 (.one 7
    4 (.two 2 3 5 .nil)))))))) (.split .hat 6 6 false false (.hubcap (.one 0 0 (.one 1 3 (.one 4 2
    (.one 5 1 (.one 6 4 (.one 7 4 (.two 2 3 6 .nil)))))))) (.split .fan1 2 6 false false (.hubcap
    (.one 0 0 (.one 1 3 (.one 2 4 (.one 5 2 (.one 6 4 (.one 7 4 (.two 3 4 3 .nil)))))))) (.hubcap
    (.one 0 0 (.one 1 3 (.one 2 2 (.one 3 4 (.one 4 1 (.one 5 2 (.one 6 4 (.one 7 4
    .nil)))))))))))))))))))))

theorem hole210_ok :
    checkScript theRedpart theDruleFork [] c2holes goal210.1 goal210.2.1 goal210.2.2 hole210 =
      true := by
  decide +kernel

/-- Goal of hole 211 of the hub size 8 presentation. -/
def goal211 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr69 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 211 of the hub size 8 presentation. -/
def hole211 : Script :=
  (.hubcap (.one 0 1 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 5 .nil)))))))

theorem hole211_ok :
    checkScript theRedpart theDruleFork [] c2holes goal211.1 goal211.2.1 goal211.2.2 hole211 =
      true := by
  decide +kernel

/-- Goal of hole 212 of the hub size 8 presentation. -/
def goal212 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr69 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 212 of the hub size 8 presentation. -/
def hole212 : Script :=
  (.hubcap (.one 2 3 (.one 3 1 (.one 6 4 (.one 7 4 (.two 0 1 3 (.two 4 5 5 .nil)))))))

theorem hole212_ok :
    checkScript theRedpart theDruleFork [] c2holes goal212.1 goal212.2.1 goal212.2.2 hole212 =
      true := by
  decide +kernel

/-- Goal of hole 213 of the hub size 8 presentation. -/
def goal213 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr69 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr69 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr69 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 213 of the hub size 8 presentation. -/
def hole213 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 2 3 (.one 3 2 (.one 6 4 (.one 7 4 (.two 0 1 3 (.two
    4 5 4 .nil))))))) (.split .spoke 4 6 false false (.hubcap (.one 6 4 (.one 7 4 (.two 0 1 3 (.two
    2 3 5 (.two 4 5 4 .nil)))))) (.split .hat 1 5 false false (.hubcap (.one 0 0 (.one 1 3 (.one 6
    4 (.one 7 4 (.two 2 3 5 (.two 4 5 4 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 1
    (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 5 (.two 4 5 4 .nil))))))) (.split .fan1 2 5 true false
    .reducible (.split .fan1 3 5 true false .reducible (.split .hat 4 5 false false (.hubcap (.one
    0 0 (.one 1 3 (.one 4 1 (.one 5 3 (.one 6 4 (.one 7 4 (.two 2 3 5 .nil)))))))) (.hubcap (.one 0
    0 (.one 1 3 (.one 6 4 (.one 7 4 (.two 2 3 6 (.two 4 5 3 .nil))))))))))))))

theorem hole213_ok :
    checkScript theRedpart theDruleFork [] c2holes goal213.1 goal213.2.1 goal213.2.2 hole213 =
      true := by
  decide +kernel

/-- Goal of hole 214 of the hub size 8 presentation. -/
def goal214 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr89 .pr69 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr55 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 214 of the hub size 8 presentation. -/
def hole214 : Script :=
  (.split .spoke 4 6 true false (.hubcap (.one 6 4 (.one 7 4 (.two 0 1 3 (.two 2 3 4 (.two 4 5 5
    .nil)))))) (.split .spoke 0 8 false false (.hubcap (.one 0 0 (.one 5 3 (.one 6 4 (.one 7 4
    (.two 1 4 4 (.two 2 3 5 .nil))))))) (.split .spoke 3 6 false false (.hubcap (.one 3 2 (.one 5 3
    (.one 6 4 (.one 7 4 (.two 0 1 3 (.two 2 4 4 .nil))))))) (.hubcap (.one 5 3 (.one 6 4 (.one 7 4
    (.two 0 1 3 (.two 2 3 5 (.two 2 4 5 (.two 3 4 3 .nil)))))))))))

theorem hole214_ok :
    checkScript theRedpart theDruleFork [] c2holes goal214.1 goal214.2.1 goal214.2.2 hole214 =
      true := by
  decide +kernel

/-- Goal of hole 215 of the hub size 8 presentation. -/
def goal215 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr89 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 215 of the hub size 8 presentation. -/
def hole215 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 2 (.one 6 4 (.one 7 4 (.two 4 5 5 .nil))))))))

theorem hole215_ok :
    checkScript theRedpart theDruleFork [] c2holes goal215.1 goal215.2.1 goal215.2.2 hole215 =
      true := by
  decide +kernel

/-- Goal of hole 216 of the hub size 8 presentation. -/
def goal216 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 216 of the hub size 8 presentation. -/
def hole216 : Script :=
  (.hubcap (.one 2 2 (.one 3 0 (.one 6 4 (.one 7 4 (.two 0 1 5 (.two 4 5 5 .nil)))))))

theorem hole216_ok :
    checkScript theRedpart theDruleFork [] c2holes goal216.1 goal216.2.1 goal216.2.2 hole216 =
      true := by
  decide +kernel

/-- Goal of hole 217 of the hub size 8 presentation. -/
def goal217 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr55 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr56 .nil)))))))), (.cons .pr77 .pr55 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr56
    .nil)))))))))

/-- Hole 217 of the hub size 8 presentation. -/
def hole217 : Script :=
  .reducible

theorem hole217_ok :
    checkScript theRedpart theDruleFork [] c2holes goal217.1 goal217.2.1 goal217.2.2 hole217 =
      true := by
  decide +kernel

/-- Goal of hole 218 of the hub size 8 presentation. -/
def goal218 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr55 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr55 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr77 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79
    .nil)))))))))

/-- Hole 218 of the hub size 8 presentation. -/
def hole218 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 6 3 (.one 7 3 (.two 2 3 5 (.two 4 5 4 .nil)))))))

theorem hole218_ok :
    checkScript theRedpart theDruleFork [] c2holes goal218.1 goal218.2.1 goal218.2.2 hole218 =
      true := by
  decide +kernel

/-- Goal of hole 219 of the hub size 8 presentation. -/
def goal219 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr55 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr55 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79
    .nil)))))))))

/-- Hole 219 of the hub size 8 presentation. -/
def hole219 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 3 (.two 2 3 4 .nil))))))))

theorem hole219_ok :
    checkScript theRedpart theDruleFork [] c2holes goal219.1 goal219.2.1 goal219.2.2 hole219 =
      true := by
  decide +kernel

/-- Goal of hole 220 of the hub size 8 presentation. -/
def goal220 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr55 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr55 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79
    .nil)))))))))

/-- Hole 220 of the hub size 8 presentation. -/
def hole220 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 2 4 (.one 3 3 (.one 4 2 (.one 5 0 (.one 6 3 (.one 7 3
    .nil)))))))))

theorem hole220_ok :
    checkScript theRedpart theDruleFork [] c2holes goal220.1 goal220.2.1 goal220.2.2 hole220 =
      true := by
  decide +kernel

/-- Goal of hole 221 of the hub size 8 presentation. -/
def goal221 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr55 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr55 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79
    .nil)))))))))

/-- Hole 221 of the hub size 8 presentation. -/
def hole221 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 6 3 (.one 7 3 (.two 2 3 5 (.two 4 5 4 .nil)))))))

theorem hole221_ok :
    checkScript theRedpart theDruleFork [] c2holes goal221.1 goal221.2.1 goal221.2.2 hole221 =
      true := by
  decide +kernel

/-- Goal of hole 222 of the hub size 8 presentation. -/
def goal222 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr55 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr55 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr79 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79
    .nil)))))))))

/-- Hole 222 of the hub size 8 presentation. -/
def hole222 : Script :=
  (.hubcap (.one 0 3 (.one 1 2 (.one 2 2 (.one 3 2 (.one 6 3 (.one 7 3 (.two 4 5 5 .nil))))))))

theorem hole222_ok :
    checkScript theRedpart theDruleFork [] c2holes goal222.1 goal222.2.1 goal222.2.2 hole222 =
      true := by
  decide +kernel

/-- Goal of hole 223 of the hub size 8 presentation. -/
def goal223 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr55 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr55 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr56 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr79
    .nil)))))))))

/-- Hole 223 of the hub size 8 presentation. -/
def hole223 : Script :=
  (.split .hat 4 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 4 0 (.one 5 4 (.one 6 3 (.one 7 3
    (.two 2 3 4 .nil)))))))) (.split .hat 5 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 4 2
    (.one 5 2 (.one 6 3 (.one 7 3 (.two 2 3 5 .nil)))))))) (.split .hat 6 5 false false (.hubcap
    (.one 0 3 (.one 1 2 (.one 4 2 (.one 5 2 (.one 6 3 (.one 7 3 (.two 2 3 5 .nil)))))))) (.split
    .fan1 3 5 false false (.hubcap (.one 0 3 (.one 1 2 (.one 6 3 (.one 7 3 (.two 2 3 5 (.two 4 5 4
    .nil))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 3 (.two 2 3 4
    .nil))))))))))))

theorem hole223_ok :
    checkScript theRedpart theDruleFork [] c2holes goal223.1 goal223.2.1 goal223.2.2 hole223 =
      true := by
  decide +kernel

/-- Goal of hole 224 of the hub size 8 presentation. -/
def goal224 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 224 of the hub size 8 presentation. -/
def hole224 : Script :=
  (.hubcap (.one 4 0 (.one 5 3 (.one 6 4 (.one 7 4 (.two 0 1 4 (.two 2 3 5 .nil)))))))

theorem hole224_ok :
    checkScript theRedpart theDruleFork [] c2holes goal224.1 goal224.2.1 goal224.2.2 hole224 =
      true := by
  decide +kernel

/-- Goal of hole 225 of the hub size 8 presentation. -/
def goal225 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 225 of the hub size 8 presentation. -/
def hole225 : Script :=
  (.hubcap (.one 4 2 (.one 5 0 (.one 6 4 (.one 7 4 (.two 0 1 4 (.two 2 3 6 .nil)))))))

theorem hole225_ok :
    checkScript theRedpart theDruleFork [] c2holes goal225.1 goal225.2.1 goal225.2.2 hole225 =
      true := by
  decide +kernel

/-- Goal of hole 226 of the hub size 8 presentation. -/
def goal226 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr66
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr66 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 226 of the hub size 8 presentation. -/
def hole226 : Script :=
  (.split .hat 7 6 true false .reducible (.split .spoke 2 6 true false (.hubcap (.one 0 1 (.one 1 2
    (.one 6 4 (.one 7 3 (.two 2 3 5 (.two 4 5 5 .nil))))))) (.split .spoke 3 6 false false (.hubcap
    (.one 0 2 (.one 1 2 (.one 2 3 (.one 7 3 (.two 3 6 5 (.two 4 5 5 .nil))))))) (.split .spoke 4 6
    false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 4 (.one 3 0 (.one 4 2 (.one 5 3 (.one 6 4
    (.one 7 3 .nil))))))))) (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 6 3
    (.one 7 3 (.two 2 3 5 (.two 4 5 5 .nil))))))) (.hubcap (.one 0 2 (.one 1 2 (.one 6 4 (.one 7 3
    (.two 2 3 4 (.two 4 5 5 .nil))))))))))))

theorem hole226_ok :
    checkScript theRedpart theDruleFork [] c2holes goal226.1 goal226.2.1 goal226.2.2 hole226 =
      true := by
  decide +kernel

/-- Goal of hole 227 of the hub size 8 presentation. -/
def goal227 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr66
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr66 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr59
    .nil)))))))))

/-- Hole 227 of the hub size 8 presentation. -/
def hole227 : Script :=
  (.hubcap (.one 1 2 (.one 4 2 (.one 6 4 (.one 7 4 (.two 0 5 4 (.two 2 3 4 .nil)))))))

theorem hole227_ok :
    checkScript theRedpart theDruleFork [] c2holes goal227.1 goal227.2.1 goal227.2.2 hole227 =
      true := by
  decide +kernel

/-- Goal of hole 228 of the hub size 8 presentation. -/
def goal228 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr66
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr69 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr66 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr69
    .nil)))))))))

/-- Hole 228 of the hub size 8 presentation. -/
def hole228 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 6 3 (.one 7 3 (.two 2 3 5 (.two 4 5 5 .nil)))))))

theorem hole228_ok :
    checkScript theRedpart theDruleFork [] c2holes goal228.1 goal228.2.1 goal228.2.2 hole228 =
      true := by
  decide +kernel

/-- Goal of hole 229 of the hub size 8 presentation. -/
def goal229 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr66
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr66 (.cons .pr67 .pr59
    (.cons .pr67 .pr79 (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 229 of the hub size 8 presentation. -/
def hole229 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 5 5 (.two 3 4 3 .nil)))))))

theorem hole229_ok :
    checkScript theRedpart theDruleFork [] c2holes goal229.1 goal229.2.1 goal229.2.2 hole229 =
      true := by
  decide +kernel

/-- Goal of hole 230 of the hub size 8 presentation. -/
def goal230 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr66
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr66 (.cons .pr67 .pr59
    (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr67 .pr79 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 230 of the hub size 8 presentation. -/
def hole230 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 5 (.two 4 5 3 .nil)))))))

theorem hole230_ok :
    checkScript theRedpart theDruleFork [] c2holes goal230.1 goal230.2.1 goal230.2.2 hole230 =
      true := by
  decide +kernel

/-- Goal of hole 231 of the hub size 8 presentation. -/
def goal231 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr66
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr66 (.cons .pr67 .pr55
    (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 231 of the hub size 8 presentation. -/
def hole231 : Script :=
  (.split .spoke 2 6 true false .reducible (.split .spoke 3 6 false false (.hubcap (.one 0 2 (.one
    1 2 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 4 .nil))))))) (.split .spoke 5 6 true false
    (.hubcap (.one 0 2 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 4 .nil))))))) (.split
    .hat 3 5 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 3 (.one 4 2 (.one 6 4 (.one 7 4 (.two
    3 5 3 .nil)))))))) (.split .hat 4 5 false false (.hubcap (.one 0 2 (.one 1 2 (.one 6 4 (.one 7
    4 (.two 2 3 4 (.two 4 5 4 .nil))))))) (.hubcap (.one 0 2 (.one 1 2 (.one 2 3 (.one 3 2 (.one 4
    1 (.one 5 2 (.one 6 4 (.one 7 4 .nil))))))))))))))

theorem hole231_ok :
    checkScript theRedpart theDruleFork [] c2holes goal231.1 goal231.2.1 goal231.2.2 hole231 =
      true := by
  decide +kernel

/-- Goal of hole 232 of the hub size 8 presentation. -/
def goal232 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr79 (.cons .pr55 .pr66
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr79 (.cons .pr55 .pr66 (.cons .pr67 .pr69
    (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 232 of the hub size 8 presentation. -/
def hole232 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 1 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two
    4 5 5 .nil))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 1 (.one 1 2 (.one 2 1 (.one 5
    4 (.one 6 4 (.one 7 4 (.two 3 4 4 .nil)))))))) (.split .spoke 5 6 false false (.hubcap (.one 0
    1 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 5 (.two 4 5 4 .nil))))))) (.split .hat 2 6 false
    false (.hubcap (.one 0 1 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 4 4 (.two 3 5 5 .nil)))))))
    (.hubcap (.one 0 1 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 5 .nil)))))))))))

theorem hole232_ok :
    checkScript theRedpart theDruleFork [] c2holes goal232.1 goal232.2.1 goal232.2.2 hole232 =
      true := by
  decide +kernel

/-- Goal of hole 233 of the hub size 8 presentation. -/
def goal233 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr66
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr66 (.cons .pr55 .pr66 (.cons .pr67 .pr69
    (.cons .pr67 .pr56 (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr55 .pr69 (.cons .pr55 .pr55
    .nil)))))))))

/-- Hole 233 of the hub size 8 presentation. -/
def hole233 : Script :=
  (.split .fan2 0 5 true false .reducible (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.one 1
    2 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 4 .nil))))))) (.split .spoke 3 6 false false
    (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 5 3 (.one 6 4 (.one 7 4 (.two 3 4 4 .nil))))))))
    (.split .hat 3 5 false false (.hubcap (.one 0 2 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two
    4 5 4 .nil))))))) (.split .spoke 5 6 true false (.hubcap (.one 0 2 (.one 1 2 (.one 6 4 (.one 7
    4 (.two 2 3 5 (.two 4 5 3 .nil))))))) (.split .hat 4 6 false false (.hubcap (.one 0 2 (.one 1 2
    (.one 2 3 (.one 3 2 (.one 4 0 (.one 5 3 (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 4 5 true
    false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 3 (.one 4 1 (.one 5 2 (.one 6 4 (.one 7 4
    .nil))))))))) (.hubcap (.one 0 2 (.one 1 2 (.one 2 3 (.one 5 2 (.one 6 4 (.one 7 4 (.two 3 4 3
    .nil)))))))))))))))

theorem hole233_ok :
    checkScript theRedpart theDruleFork [] c2holes goal233.1 goal233.2.1 goal233.2.2 hole233 =
      true := by
  decide +kernel

/-- Goal of hole 234 of the hub size 8 presentation. -/
def goal234 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr56 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr79 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr56
    .nil)))))))))

/-- Hole 234 of the hub size 8 presentation. -/
def hole234 : Script :=
  .reducible

theorem hole234_ok :
    checkScript theRedpart theDruleFork [] c2holes goal234.1 goal234.2.1 goal234.2.2 hole234 =
      true := by
  decide +kernel

/-- Goal of hole 235 of the hub size 8 presentation. -/
def goal235 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr79 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr79
    .nil)))))))))

/-- Hole 235 of the hub size 8 presentation. -/
def hole235 : Script :=
  (.hubcap (.one 0 1 (.one 1 2 (.one 2 4 (.one 7 3 (.two 3 6 5 (.two 4 5 5 .nil)))))))

theorem hole235_ok :
    checkScript theRedpart theDruleFork [] c2holes goal235.1 goal235.2.1 goal235.2.2 hole235 =
      true := by
  decide +kernel

/-- Goal of hole 236 of the hub size 8 presentation. -/
def goal236 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr79 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr79
    .nil)))))))))

/-- Hole 236 of the hub size 8 presentation. -/
def hole236 : Script :=
  (.hubcap (.one 0 1 (.one 1 3 (.one 4 2 (.one 7 3 (.two 2 3 5 (.two 5 6 6 .nil)))))))

theorem hole236_ok :
    checkScript theRedpart theDruleFork [] c2holes goal236.1 goal236.2.1 goal236.2.2 hole236 =
      true := by
  decide +kernel

/-- Goal of hole 237 of the hub size 8 presentation. -/
def goal237 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr79 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr79
    .nil)))))))))

/-- Hole 237 of the hub size 8 presentation. -/
def hole237 : Script :=
  (.hubcap (.one 0 1 (.one 1 3 (.one 3 2 (.one 6 4 (.one 7 3 (.two 2 4 4 (.two 2 5 6 (.two 4 5 5
    .nil)))))))))

theorem hole237_ok :
    checkScript theRedpart theDruleFork [] c2holes goal237.1 goal237.2.1 goal237.2.2 hole237 =
      true := by
  decide +kernel

/-- Goal of hole 238 of the hub size 8 presentation. -/
def goal238 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr55
    (.cons .pr55 .pr59 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr79 (.cons .pr66 .pr59
    (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr55 (.cons .pr55 .pr79
    .nil)))))))))

/-- Hole 238 of the hub size 8 presentation. -/
def hole238 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 0 1 (.one 1 3 (.one 2 2 (.one 3 4 (.one 4 0 (.one 5
    4 (.one 6 3 (.one 7 3 .nil))))))))) (.split .hat 2 5 false false (.hubcap (.one 0 1 (.one 1 2
    (.one 2 3 (.one 3 3 (.one 6 3 (.one 7 3 (.two 4 5 5 .nil)))))))) (.split .fan1 2 5 true false
    .reducible (.split .hat 3 6 false false (.hubcap (.one 0 1 (.one 1 3 (.one 2 2 (.one 3 2 (.one
    4 2 (.one 5 4 (.one 6 3 (.one 7 3 .nil))))))))) (.split .hat 4 5 false false (.hubcap (.one 0 1
    (.one 1 3 (.one 6 3 (.one 7 3 (.two 2 3 5 (.two 4 5 5 .nil))))))) (.split .hat 3 5 true false
    (.hubcap (.one 0 1 (.one 1 3 (.one 2 3 (.one 3 3 (.one 4 1 (.one 5 3 (.one 6 3 (.one 7 3
    .nil))))))))) (.split .hat 5 6 false false (.hubcap (.one 0 1 (.one 1 3 (.one 4 2 (.one 5 2
    (.one 6 3 (.one 7 3 (.two 2 3 6 .nil)))))))) (.split .hat 5 5 true false (.hubcap (.one 0 1
    (.one 1 3 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 3 (.two 2 3 5 .nil)))))))) (.split .hat 0 6
    false false (.hubcap (.one 0 0 (.one 1 3 (.one 4 2 (.one 5 3 (.one 6 3 (.one 7 3 (.two 2 3 6
    .nil)))))))) (.split .fan1 0 5 false false (.hubcap (.one 0 0 (.one 1 3 (.one 4 2 (.one 5 3
    (.one 6 3 (.one 7 3 (.two 2 3 6 .nil)))))))) (.split .fan2 0 5 true false .reducible (.split
    .fan1 2 6 false false (.hubcap (.one 0 1 (.one 1 3 (.one 2 4 (.one 5 3 (.one 6 3 (.one 7 3
    (.two 3 4 3 .nil)))))))) (.hubcap (.one 0 1 (.one 1 3 (.one 2 2 (.one 3 4 (.one 4 1 (.one 5 3
    (.one 6 3 (.one 7 3 .nil)))))))))))))))))))))

theorem hole238_ok :
    checkScript theRedpart theDruleFork [] c2holes goal238.1 goal238.2.1 goal238.2.2 hole238 =
      true := by
  decide +kernel

/-- Goal of hole 239 of the hub size 8 presentation. -/
def goal239 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons .pr59 .pr59 (.cons .pr55 .pr69
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr79 .nil)))))))), (.cons .pr77 .pr69 (.cons .pr55 .pr79 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr55 .pr79
    .nil)))))))))

/-- Hole 239 of the hub size 8 presentation. -/
def hole239 : Script :=
  (.hubcap (.one 0 1 (.one 1 3 (.one 6 3 (.one 7 3 (.two 2 3 6 (.two 4 5 4 .nil)))))))

theorem hole239_ok :
    checkScript theRedpart theDruleFork [] c2holes goal239.1 goal239.2.1 goal239.2.2 hole239 =
      true := by
  decide +kernel

/-- Goal of hole 240 of the hub size 8 presentation. -/
def goal240 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons7 .pr69 .pr59 .pr55 (.cons .pr55
    .pr79 (.cons .pr67 .pr59 (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55
    .pr69 (.cons .pr55 .pr56 .nil)))))))), (.cons7 .pr69 .pr59 .pr55 (.cons .pr55 .pr79 (.cons
    .pr67 .pr59 (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons
    .pr55 .pr56 .nil)))))))))

/-- Hole 240 of the hub size 8 presentation. -/
def hole240 : Script :=
  (.hubcap (.one 2 2 (.one 3 2 (.one 6 4 (.one 7 4 (.two 0 1 3 (.two 4 5 5 .nil)))))))

theorem hole240_ok :
    checkScript theRedpart theDruleFork [] c2holes goal240.1 goal240.2.1 goal240.2.2 hole240 =
      true := by
  decide +kernel

/-- Goal of hole 241 of the hub size 8 presentation. -/
def goal241 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons7 .pr69 .pr59 .pr55 (.cons .pr55
    .pr79 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55
    .pr69 (.cons .pr55 .pr66 .nil)))))))), (.cons7 .pr69 .pr59 .pr55 (.cons .pr55 .pr79 (.cons
    .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons
    .pr55 .pr66 .nil)))))))))

/-- Hole 241 of the hub size 8 presentation. -/
def hole241 : Script :=
  (.hubcap (.one 0 0 (.one 1 3 (.one 6 3 (.one 7 3 (.two 2 3 6 (.two 4 5 5 .nil)))))))

theorem hole241_ok :
    checkScript theRedpart theDruleFork [] c2holes goal241.1 goal241.2.1 goal241.2.2 hole241 =
      true := by
  decide +kernel

/-- Goal of hole 242 of the hub size 8 presentation. -/
def goal242 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons7 .pr69 .pr59 .pr55 (.cons .pr55
    .pr79 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55
    .pr69 (.cons .pr55 .pr56 .nil)))))))), (.cons7 .pr69 .pr59 .pr55 (.cons .pr55 .pr79 (.cons
    .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons
    .pr55 .pr55 .nil)))))))))

/-- Hole 242 of the hub size 8 presentation. -/
def hole242 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 1 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 5 (.two
    4 5 4 .nil))))))) (.split .spoke 3 6 false false (.hubcap (.one 0 1 (.one 1 3 (.one 2 2 (.one 4
    0 (.one 6 4 (.one 7 4 (.two 3 5 6 .nil)))))))) (.split .spoke 4 6 false false (.hubcap (.one 0
    1 (.one 1 3 (.one 6 4 (.one 7 4 (.two 2 3 5 (.two 4 5 3 .nil))))))) (.split .hat 2 5 false
    false (.hubcap (.one 0 1 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 5 (.two 4 5 4 .nil)))))))
    (.split .hat 0 6 true false .reducible (.split .fan1 2 5 true false .reducible (.split .hat 4 5
    false false (.hubcap (.one 0 0 (.one 1 3 (.one 6 4 (.one 7 4 (.two 2 3 5 (.two 4 5 4
    .nil))))))) (.split .hat 3 5 true false (.hubcap (.one 0 0 (.one 1 3 (.one 2 3 (.one 3 3 (.one
    4 1 (.one 5 2 (.one 6 4 (.one 7 4 .nil))))))))) (.split .hat 5 6 false false (.hubcap (.one 0 0
    (.one 1 3 (.one 4 2 (.one 5 1 (.one 6 4 (.one 7 4 (.two 2 3 6 .nil)))))))) (.split .hat 5 5
    true false (.hubcap (.one 0 0 (.one 1 3 (.one 4 2 (.one 5 2 (.one 6 4 (.one 7 4 (.two 2 3 5
    .nil)))))))) (.split .hat 6 6 false false (.hubcap (.one 0 0 (.one 1 3 (.one 4 2 (.one 5 1
    (.one 6 4 (.one 7 4 (.two 2 3 6 .nil)))))))) (.split .fan1 2 6 false false (.hubcap (.one 0 0
    (.one 1 3 (.one 2 4 (.one 5 2 (.one 6 4 (.one 7 4 (.two 3 4 3 .nil)))))))) (.hubcap (.one 0 0
    (.one 1 3 (.one 2 2 (.one 3 4 (.one 4 1 (.one 5 2 (.one 6 4 (.one 7 4 .nil)))))))))))))))))))))

theorem hole242_ok :
    checkScript theRedpart theDruleFork [] c2holes goal242.1 goal242.2.1 goal242.2.2 hole242 =
      true := by
  decide +kernel

/-- Goal of hole 243 of the hub size 8 presentation. -/
def goal243 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons7 .pr69 .pr59 .pr55 (.cons .pr55
    .pr79 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55
    .pr69 (.cons .pr55 .pr56 .nil)))))))), (.cons7 .pr69 .pr59 .pr55 (.cons .pr55 .pr79 (.cons
    .pr77 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons
    .pr55 .pr55 .nil)))))))))

/-- Hole 243 of the hub size 8 presentation. -/
def hole243 : Script :=
  (.hubcap (.one 0 1 (.one 1 2 (.one 6 4 (.one 7 4 (.two 2 3 4 (.two 4 5 5 .nil)))))))

theorem hole243_ok :
    checkScript theRedpart theDruleFork [] c2holes goal243.1 goal243.2.1 goal243.2.2 hole243 =
      true := by
  decide +kernel

/-- Goal of hole 244 of the hub size 8 presentation. -/
def goal244 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))), (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil))))))))], (.cons7 .pr69 .pr59 .pr55 (.cons .pr55
    .pr79 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55
    .pr69 (.cons .pr55 .pr56 .nil)))))))), (.cons7 .pr69 .pr59 .pr55 (.cons .pr55 .pr79 (.cons
    .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons
    .pr55 .pr55 .nil)))))))))

/-- Hole 244 of the hub size 8 presentation. -/
def hole244 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 2 2 (.one 3 2 (.one 6 4 (.one 7 4 (.two 0 1 3 (.two
    4 5 5 .nil))))))) (.split .hat 4 5 true false (.hubcap (.one 6 4 (.one 7 4 (.two 0 1 3 (.two 2
    3 5 (.two 4 5 4 .nil)))))) (.split .hat 2 5 false false (.hubcap (.one 0 1 (.one 1 2 (.one 6 4
    (.one 7 4 (.two 2 3 4 (.two 4 5 5 .nil))))))) (.split .hat 0 6 true false .reducible (.split
    .fan1 2 5 true false .reducible (.split .spoke 4 6 false false (.hubcap (.one 0 0 (.one 1 3
    (.one 6 4 (.one 7 4 (.two 2 3 5 (.two 4 5 4 .nil))))))) (.split .hat 3 5 false false (.hubcap
    (.one 0 0 (.one 1 3 (.one 2 2 (.one 3 2 (.one 6 4 (.one 7 4 (.two 4 5 5 .nil)))))))) (.hubcap
    (.one 0 0 (.one 1 3 (.one 2 4 (.one 3 1 (.one 4 1 (.one 5 3 (.one 6 4 (.one 7 4
    .nil))))))))))))))))

theorem hole244_ok :
    checkScript theRedpart theDruleFork [] c2holes goal244.1 goal244.2.1 goal244.2.2 hole244 =
      true := by
  decide +kernel

/-- The goals of the holes of part 6. -/
def part6Holes : List ScriptGoal :=
  [goal210, goal211, goal212, goal213, goal214, goal215, goal216, goal217, goal218, goal219,
    goal220, goal221, goal222, goal223, goal224, goal225, goal226, goal227, goal228, goal229,
    goal230, goal231, goal232, goal233, goal234, goal235, goal236, goal237, goal238, goal239,
    goal240, goal241, goal242, goal243, goal244]

theorem part6Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part6Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole210_ok, ?_⟩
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
