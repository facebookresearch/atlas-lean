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
# Presentation for hub size 7, part 7

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 240 of the hub size 7 presentation. -/
def goal240 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr56 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr77 .pr59
    (.cons .pr77 .pr59 .nil))))))))

/-- Hole 240 of the hub size 7 presentation. -/
def hole240 : Script :=
  (.split .hat 1 6 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 3 (.one 4 0 (.one 5 0 (.two 1 6
    3 .nil))))))) (.split .spoke 1 7 true false (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0
    (.one 6 2 (.two 1 3 4 .nil))))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 2 2
    (.one 3 3 (.one 4 0 (.one 5 0 (.two 1 6 3 .nil))))))) (.split .hat 2 5 false false (.hubcap
    (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 3 (.two 1 3 3 .nil))))))) (.hubcap (.one 0 2
    (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 0 (.one 5 0 (.one 6 2 .nil))))))))))))

theorem hole240_ok :
    checkScript theRedpart theDruleFork [] c2holes goal240.1 goal240.2.1 goal240.2.2 hole240 =
      true := by
  decide +kernel

/-- Goal of hole 241 of the hub size 7 presentation. -/
def goal241 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr55 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 241 of the hub size 7 presentation. -/
def hole241 : Script :=
  (.hubcap (.one 0 3 (.one 2 2 (.one 3 2 (.one 4 0 (.two 1 5 1 (.two 1 6 2 (.two 5 6 4 .nil))))))))

theorem hole241_ok :
    checkScript theRedpart theDruleFork [] c2holes goal241.1 goal241.2.1 goal241.2.2 hole241 =
      true := by
  decide +kernel

/-- Goal of hole 242 of the hub size 7 presentation. -/
def goal242 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons
    .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 242 of the hub size 7 presentation. -/
def hole242 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 3 (.one 4 0 (.two 5 6 3 .nil)))))))

theorem hole242_ok :
    checkScript theRedpart theDruleFork [] c2holes goal242.1 goal242.2.1 goal242.2.2 hole242 =
      true := by
  decide +kernel

/-- Goal of hole 243 of the hub size 7 presentation. -/
def goal243 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 243 of the hub size 7 presentation. -/
def hole243 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 0 (.one 4 0 (.one 6 2 (.two 1 5 4 .nil)))))))

theorem hole243_ok :
    checkScript theRedpart theDruleFork [] c2holes goal243.1 goal243.2.1 goal243.2.2 hole243 =
      true := by
  decide +kernel

/-- Goal of hole 244 of the hub size 7 presentation. -/
def goal244 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr79 .pr59 (.cons .pr99 .pr59 (.cons
    .pr66 .pr59 .nil))))))))

/-- Hole 244 of the hub size 7 presentation. -/
def hole244 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 (-1) (.one 6 2 (.two 1 3 5 .nil)))))))

theorem hole244_ok :
    checkScript theRedpart theDruleFork [] c2holes goal244.1 goal244.2.1 goal244.2.2 hole244 =
      true := by
  decide +kernel

/-- Goal of hole 245 of the hub size 7 presentation. -/
def goal245 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr79 .nil))))))), (.cons .pr55 .pr69 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr79 .pr59 (.cons .pr78 .pr59 (.cons
    .pr66 .pr79 .nil))))))))

/-- Hole 245 of the hub size 7 presentation. -/
def hole245 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 (-1) (.one 6 2 (.two 1 3 5 .nil)))))))

theorem hole245_ok :
    checkScript theRedpart theDruleFork [] c2holes goal245.1 goal245.2.1 goal245.2.2 hole245 =
      true := by
  decide +kernel

/-- Goal of hole 246 of the hub size 7 presentation. -/
def goal246 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr66 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr79 .pr59 (.cons .pr78 .pr59 (.cons6 .pr56 .pr55 .nil))))))), (.cons .pr55 .pr66
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr79 .pr59 (.cons .pr78 .pr59
    (.cons6 .pr56 .pr55 .nil))))))))

/-- Hole 246 of the hub size 7 presentation. -/
def hole246 : Script :=
  .reducible

theorem hole246_ok :
    checkScript theRedpart theDruleFork [] c2holes goal246.1 goal246.2.1 goal246.2.2 hole246 =
      true := by
  decide +kernel

/-- Goal of hole 247 of the hub size 7 presentation. -/
def goal247 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr56 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr66 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr79 .pr59 (.cons .pr88 .pr59 (.cons6
    .pr56 .pr69 .nil))))))))

/-- Hole 247 of the hub size 7 presentation. -/
def hole247 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 2 (.two 1 3 4 .nil)))))))

theorem hole247_ok :
    checkScript theRedpart theDruleFork [] c2holes goal247.1 goal247.2.1 goal247.2.2 hole247 =
      true := by
  decide +kernel

/-- Goal of hole 248 of the hub size 7 presentation. -/
def goal248 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr56 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr66 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr79 .pr59 (.cons .pr77 .pr59 (.cons6
    .pr56 .pr69 .nil))))))))

/-- Hole 248 of the hub size 7 presentation. -/
def hole248 : Script :=
  (.split .hat 1 5 true false (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 1 (.one 6 2 (.two 1 3
    3 .nil))))))) (.split .spoke 1 7 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 3 (.one 4 0
    (.one 6 1 (.two 1 5 2 .nil))))))) (.split .hat 2 6 false false (.hubcap (.one 0 2 (.one 2 2
    (.one 4 0 (.one 5 2 (.one 6 1 (.two 1 3 3 .nil))))))) (.split .hat 2 5 true false (.hubcap
    (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 1 (.one 6 1 (.two 1 3 4 .nil))))))) (.hubcap (.one 0 2
    (.one 2 2 (.one 3 2 (.one 4 0 (.one 6 1 (.two 1 5 3 .nil)))))))))))

theorem hole248_ok :
    checkScript theRedpart theDruleFork [] c2holes goal248.1 goal248.2.1 goal248.2.2 hole248 =
      true := by
  decide +kernel

/-- Goal of hole 249 of the hub size 7 presentation. -/
def goal249 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr79 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr79 .pr59 (.cons .pr88 .pr59 (.cons
    .pr66 .pr56 .nil))))))))

/-- Hole 249 of the hub size 7 presentation. -/
def hole249 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 1 (.two 1 3 5 .nil)))))))

theorem hole249_ok :
    checkScript theRedpart theDruleFork [] c2holes goal249.1 goal249.2.1 goal249.2.2 hole249 =
      true := by
  decide +kernel

/-- Goal of hole 250 of the hub size 7 presentation. -/
def goal250 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr79
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr79 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr79 (.cons .pr79 .pr59 (.cons .pr77 .pr59 (.cons
    .pr66 .pr56 .nil))))))))

/-- Hole 250 of the hub size 7 presentation. -/
def hole250 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 4 0 (.one 6 1 (.two 1 5 4 .nil)))))))

theorem hole250_ok :
    checkScript theRedpart theDruleFork [] c2holes goal250.1 goal250.2.1 goal250.2.2 hole250 =
      true := by
  decide +kernel

/-- Goal of hole 251 of the hub size 7 presentation. -/
def goal251 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr79 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr56
    (.cons .pr79 .pr59 (.cons7 .pr59 .pr59 .pr79 (.cons .pr66 .pr56 .nil))))))), (.cons .pr55 .pr79
    (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr56 (.cons .pr79 .pr59 (.cons7 .pr59 .pr59
    .pr79 (.cons .pr66 .pr56 .nil))))))))

/-- Hole 251 of the hub size 7 presentation. -/
def hole251 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 1 (.two 1 3 5 .nil)))))))

theorem hole251_ok :
    checkScript theRedpart theDruleFork [] c2holes goal251.1 goal251.2.1 goal251.2.2 hole251 =
      true := by
  decide +kernel

/-- Goal of hole 252 of the hub size 7 presentation. -/
def goal252 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr79 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr69
    .pr59 (.cons .pr79 .pr59 (.cons7 .pr59 .pr59 .pr56 (.cons .pr66 .pr56 .nil))))))), (.cons .pr55
    .pr79 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr69 .pr59 (.cons .pr79 .pr59
    (.cons7 .pr59 .pr59 .pr56 (.cons .pr66 .pr56 .nil))))))))

/-- Hole 252 of the hub size 7 presentation. -/
def hole252 : Script :=
  (.split .spoke 1 7 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 2 (.one 4 0 (.one 6 1 (.two 1
    5 3 .nil))))))) (.split .spoke 4 7 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 4 0
    (.one 6 1 (.two 1 5 4 .nil))))))) (.split .hat 1 5 true false (.hubcap (.one 0 2 (.one 2 2
    (.one 4 0 (.one 5 0 (.one 6 1 (.two 1 3 5 .nil))))))) (.split .hat 2 5 false false (.hubcap
    (.one 0 2 (.one 2 2 (.one 3 2 (.one 4 0 (.one 6 1 (.two 1 5 3 .nil))))))) (.hubcap (.one 0 2
    (.one 2 2 (.one 4 0 (.one 5 1 (.one 6 1 (.two 1 3 4 .nil)))))))))))

theorem hole252_ok :
    checkScript theRedpart theDruleFork [] c2holes goal252.1 goal252.2.1 goal252.2.2 hole252 =
      true := by
  decide +kernel

/-- Goal of hole 253 of the hub size 7 presentation. -/
def goal253 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr79 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr55 .pr59 (.cons .pr79 .pr59 (.cons7 .pr59 .pr59
    .pr56 (.cons .pr66 .pr56 .nil))))))))

/-- Hole 253 of the hub size 7 presentation. -/
def hole253 : Script :=
  (.split .fan2 3 5 true false .reducible (.split .spoke 4 7 false false (.hubcap (.one 0 2 (.one 1
    1 (.one 2 2 (.one 3 2 (.one 4 0 (.one 5 2 (.one 6 1 .nil)))))))) (.split .spoke 1 7 true false
    (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 2 (.one 6 1 (.two 1 3 3 .nil))))))) (.split .hat
    1 5 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 3 (.one 4 0 (.one 6 1 (.two 1 5 2
    .nil))))))) (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 2 (.one 6 1 (.two 1 3 3
    .nil)))))))))))

theorem hole253_ok :
    checkScript theRedpart theDruleFork [] c2holes goal253.1 goal253.2.1 goal253.2.2 hole253 =
      true := by
  decide +kernel

/-- Goal of hole 254 of the hub size 7 presentation. -/
def goal254 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 254 of the hub size 7 presentation. -/
def hole254 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 5 0 (.two 3 4 3 (.two 3 6 6 (.two 4 6 4 .nil))))))))

theorem hole254_ok :
    checkScript theRedpart theDruleFork [] c2holes goal254.1 goal254.2.1 goal254.2.2 hole254 =
      true := by
  decide +kernel

/-- Goal of hole 255 of the hub size 7 presentation. -/
def goal255 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr55 .nil))))))))

/-- Hole 255 of the hub size 7 presentation. -/
def hole255 : Script :=
  (.hubcapCut (.one 0 2 (.one 2 2 (.one 3 0 (.one 4 2 (.one 5 0 (.two 1 6 4 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, .leaf, .leaf])

theorem hole255_ok :
    checkScript theRedpart theDruleFork [] c2holes goal255.1 goal255.2.1 goal255.2.2 hole255 =
      true := by
  decide +kernel

/-- Goal of hole 256 of the hub size 7 presentation. -/
def goal256 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr55 .nil))))))))

/-- Hole 256 of the hub size 7 presentation. -/
def hole256 : Script :=
  (.hubcapCut (.one 0 2 (.one 2 2 (.one 3 2 (.one 4 0 (.one 5 0 (.two 1 6 4 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, .leaf, .leaf])

theorem hole256_ok :
    checkScript theRedpart theDruleFork [] c2holes goal256.1 goal256.2.1 goal256.2.2 hole256 =
      true := by
  decide +kernel

/-- Goal of hole 257 of the hub size 7 presentation. -/
def goal257 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr79
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr79 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr55 .nil))))))))

/-- Hole 257 of the hub size 7 presentation. -/
def hole257 : Script :=
  (.hubcapCut (.one 0 2 (.one 2 2 (.one 5 0 (.two 1 6 4 (.two 3 4 2 .nil))))) [.leaf, .leaf, .leaf,
    .leaf, .leaf])

theorem hole257_ok :
    checkScript theRedpart theDruleFork [] c2holes goal257.1 goal257.2.1 goal257.2.2 hole257 =
      true := by
  decide +kernel

/-- Goal of hole 258 of the hub size 7 presentation. -/
def goal258 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr56 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr55 .nil))))))))

/-- Hole 258 of the hub size 7 presentation. -/
def hole258 : Script :=
  (.split .spoke 6 7 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 5 0 (.one 6 0 (.two 3
    4 3 .nil))))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 5 0
    (.two 3 4 3 (.two 3 6 6 (.two 4 6 4 .nil)))))))) (.split .hat 2 5 true false .reducible (.split
    .fan1 1 5 true false .reducible (.split .hat 2 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one
    2 2 (.one 5 0 (.two 3 4 3 (.two 3 6 6 (.two 4 6 4 .nil)))))))) (.hubcap (.one 0 2 (.one 2 2
    (.one 5 0 (.two 1 6 4 (.two 3 4 2 .nil)))))))))))

theorem hole258_ok :
    checkScript theRedpart theDruleFork [] c2holes goal258.1 goal258.2.1 goal258.2.2 hole258 =
      true := by
  decide +kernel

/-- Goal of hole 259 of the hub size 7 presentation. -/
def goal259 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr56 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr55 .nil))))))))

/-- Hole 259 of the hub size 7 presentation. -/
def hole259 : Script :=
  (.split .spoke 6 7 false false (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2
    2 (.one 5 0 (.one 6 0 (.two 3 4 3 .nil))))))) (.split .fan1 3 5 true false .reducible (.split
    .hat 2 5 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 5 0 (.one 6 0 (.two 3 4 3
    .nil))))))) (.hubcap (.one 0 2 (.one 1 4 (.one 2 2 (.one 5 0 (.one 6 0 (.two 3 4 2
    .nil)))))))))) (.split .hat 1 5 true false .reducible (.split .hat 2 5 true false .reducible
    (.split .hat 1 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 5 0 (.two 3 4 3 (.two
    3 6 6 (.two 4 6 4 .nil)))))))) (.hubcap (.one 0 2 (.one 2 2 (.one 5 0 (.two 1 3 3 (.two 4 6 3
    .nil))))))))))

theorem hole259_ok :
    checkScript theRedpart theDruleFork [] c2holes goal259.1 goal259.2.1 goal259.2.2 hole259 =
      true := by
  decide +kernel

/-- Goal of hole 260 of the hub size 7 presentation. -/
def goal260 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr69 .nil))))))))

/-- Hole 260 of the hub size 7 presentation. -/
def hole260 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 0 (.one 5 0 (.two 4 6 4 .nil)))))))

theorem hole260_ok :
    checkScript theRedpart theDruleFork [] c2holes goal260.1 goal260.2.1 goal260.2.2 hole260 =
      true := by
  decide +kernel

/-- Goal of hole 261 of the hub size 7 presentation. -/
def goal261 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr69 .nil))))))))

/-- Hole 261 of the hub size 7 presentation. -/
def hole261 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 3 (.two 1 3 3 .nil)))))))

theorem hole261_ok :
    checkScript theRedpart theDruleFork [] c2holes goal261.1 goal261.2.1 goal261.2.2 hole261 =
      true := by
  decide +kernel

/-- Goal of hole 262 of the hub size 7 presentation. -/
def goal262 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr89 .pr69 .nil))))))))

/-- Hole 262 of the hub size 7 presentation. -/
def hole262 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 5 0 (.one 6 0 (.two 3 4 3 .nil)))))))

theorem hole262_ok :
    checkScript theRedpart theDruleFork [] c2holes goal262.1 goal262.2.1 goal262.2.2 hole262 =
      true := by
  decide +kernel

/-- Goal of hole 263 of the hub size 7 presentation. -/
def goal263 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr69 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr69 .nil))))))))

/-- Hole 263 of the hub size 7 presentation. -/
def hole263 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 5 0 (.two 1 6 3 (.two 3 4 3 .nil))))))

theorem hole263_ok :
    checkScript theRedpart theDruleFork [] c2holes goal263.1 goal263.2.1 goal263.2.2 hole263 =
      true := by
  decide +kernel

/-- Goal of hole 264 of the hub size 7 presentation. -/
def goal264 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr79
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr55 (.cons .pr55 .pr59 (.cons .pr77 .pr79 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr69 .nil))))))))

/-- Hole 264 of the hub size 7 presentation. -/
def hole264 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 5 0 (.two 1 6 4 (.two 3 4 2 .nil))))))

theorem hole264_ok :
    checkScript theRedpart theDruleFork [] c2holes goal264.1 goal264.2.1 goal264.2.2 hole264 =
      true := by
  decide +kernel

/-- Goal of hole 265 of the hub size 7 presentation. -/
def goal265 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr55 (.cons .pr55 .pr59 (.cons .pr77 .pr56 (.cons .pr77 .pr59 (.cons .pr66 .pr55 (.cons
    .pr77 .pr69 .nil))))))))

/-- Hole 265 of the hub size 7 presentation. -/
def hole265 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 3 1 (.one 5 0 (.two 1 4 3 (.two 1 6 4 (.two 4 6 4 .nil))))))))

theorem hole265_ok :
    checkScript theRedpart theDruleFork [] c2holes goal265.1 goal265.2.1 goal265.2.2 hole265 =
      true := by
  decide +kernel

/-- Goal of hole 266 of the hub size 7 presentation. -/
def goal266 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr55 (.cons .pr55 .pr59 (.cons .pr77 .pr56 (.cons .pr77 .pr59 (.cons .pr66 .pr69 (.cons
    .pr77 .pr69 .nil))))))))

/-- Hole 266 of the hub size 7 presentation. -/
def hole266 : Script :=
  (.split .hat 3 5 false false (.hubcap (.one 0 2 (.one 2 2 (.one 5 0 (.two 1 6 4 (.two 3 4 2
    .nil)))))) (.split .hat 2 5 true false (.hubcap (.one 0 2 (.one 2 2 (.one 3 2 (.one 4 1 (.one 5
    0 (.two 1 6 3 .nil))))))) (.split .hat 4 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2
    (.one 5 0 (.one 6 3 (.two 3 4 2 .nil))))))) (.split .hat 5 6 false false (.hubcap (.one 0 2
    (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 3 (.two 1 3 3 .nil))))))) (.split .hat 6 6 false false
    (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 5 0 (.one 6 2 (.two 3 4 3 .nil))))))) (.split .hat
    0 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 3 (.one 4 1 (.one 5 0 (.one 6 1
    .nil)))))))) (.split .hat 2 6 true false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 5 0 (.one
    6 3 (.two 3 4 2 .nil))))))) (.split .fan1 1 5 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2
    2 (.one 5 0 (.one 6 3 (.two 3 4 3 .nil))))))) (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 5 0
    (.one 6 3 (.two 3 4 2 .nil)))))))))))))))

theorem hole266_ok :
    checkScript theRedpart theDruleFork [] c2holes goal266.1 goal266.2.1 goal266.2.2 hole266 =
      true := by
  decide +kernel

/-- Goal of hole 267 of the hub size 7 presentation. -/
def goal267 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr69 .nil))))))))

/-- Hole 267 of the hub size 7 presentation. -/
def hole267 : Script :=
  (.hubcap (.one 0 2 (.one 1 4 (.one 2 2 (.one 3 0 (.one 5 0 (.two 4 6 2 .nil)))))))

theorem hole267_ok :
    checkScript theRedpart theDruleFork [] c2holes goal267.1 goal267.2.1 goal267.2.2 hole267 =
      true := by
  decide +kernel

/-- Goal of hole 268 of the hub size 7 presentation. -/
def goal268 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr69 .nil))))))))

/-- Hole 268 of the hub size 7 presentation. -/
def hole268 : Script :=
  (.hubcap (.one 0 2 (.one 1 4 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5 0 (.one 6 1 .nil))))))))

theorem hole268_ok :
    checkScript theRedpart theDruleFork [] c2holes goal268.1 goal268.2.1 goal268.2.2 hole268 =
      true := by
  decide +kernel

/-- Goal of hole 269 of the hub size 7 presentation. -/
def goal269 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr69
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr69 .nil))))))))

/-- Hole 269 of the hub size 7 presentation. -/
def hole269 : Script :=
  (.hubcap (.one 0 2 (.one 1 4 (.one 2 2 (.one 3 0 (.one 5 0 (.two 4 6 2 .nil)))))))

theorem hole269_ok :
    checkScript theRedpart theDruleFork [] c2holes goal269.1 goal269.2.1 goal269.2.2 hole269 =
      true := by
  decide +kernel

/-- Goal of hole 270 of the hub size 7 presentation. -/
def goal270 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr79 .pr69 .nil))))))))

/-- Hole 270 of the hub size 7 presentation. -/
def hole270 : Script :=
  (.split .fan1 3 5 true false .reducible (.split .spoke 6 7 false false (.hubcap (.one 0 2 (.one 2
    2 (.one 5 0 (.one 6 0 (.two 1 3 5 (.two 1 4 5 (.two 3 4 3 .nil)))))))) (.split .hat 5 6 false
    false (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 1 (.two 1 3 5 .nil)))))))
    (.split .hat 5 5 true false (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 1 (.one 5 0 (.two 4
    6 2 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 1
    (.one 4 1 (.one 5 0 (.one 6 1 .nil)))))))) (.split .fan1 1 5 true false .reducible (.split .hat
    0 5 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2 2 (.one 3 1 (.one 4 1 (.one 5 0 (.one 6 0
    .nil)))))))) (.split .fan2 1 5 true false .reducible (.split .fan2 6 5 true false .reducible
    (.split .fan1 4 5 true false (.hubcap (.one 0 2 (.one 1 4 (.one 2 2 (.one 3 1 (.one 4 0 (.one 5
    0 (.one 6 1 .nil)))))))) (.split .fan2 4 5 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2 2
    (.one 3 1 (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))) (.hubcap (.one 0 2 (.one 1 4 (.one 2 2
    (.one 3 1 (.one 4 0 (.one 5 0 (.one 6 1 .nil)))))))))))))))))))

theorem hole270_ok :
    checkScript theRedpart theDruleFork [] c2holes goal270.1 goal270.2.1 goal270.2.2 hole270 =
      true := by
  decide +kernel

/-- Goal of hole 271 of the hub size 7 presentation. -/
def goal271 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr89 .pr69 .nil))))))))

/-- Hole 271 of the hub size 7 presentation. -/
def hole271 : Script :=
  (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 5 0 (.one 6 0 (.two 3 4 3 .nil)))))))

theorem hole271_ok :
    checkScript theRedpart theDruleFork [] c2holes goal271.1 goal271.2.1 goal271.2.2 hole271 =
      true := by
  decide +kernel

/-- Goal of hole 272 of the hub size 7 presentation. -/
def goal272 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr79 (.cons
    .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr69 .nil))))))))

/-- Hole 272 of the hub size 7 presentation. -/
def hole272 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 5 0 (.two 1 3 4 (.two 4 6 2 .nil))))))

theorem hole272_ok :
    checkScript theRedpart theDruleFork [] c2holes goal272.1 goal272.2.1 goal272.2.2 hole272 =
      true := by
  decide +kernel

/-- Goal of hole 273 of the hub size 7 presentation. -/
def goal273 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr89 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr56 (.cons
    .pr77 .pr69 (.cons .pr55 .pr69 (.cons .pr89 .pr59 (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr69 .nil))))))))

/-- Hole 273 of the hub size 7 presentation. -/
def hole273 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 0 (.one 5 0 (.two 4 6 4 .nil)))))))

theorem hole273_ok :
    checkScript theRedpart theDruleFork [] c2holes goal273.1 goal273.2.1 goal273.2.2 hole273 =
      true := by
  decide +kernel

/-- Goal of hole 274 of the hub size 7 presentation. -/
def goal274 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr56 (.cons
    .pr77 .pr69 (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr69 .nil))))))))

/-- Hole 274 of the hub size 7 presentation. -/
def hole274 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 0 (.one 5 0 (.one 6 3 (.two 1 3 3 .nil)))))))

theorem hole274_ok :
    checkScript theRedpart theDruleFork [] c2holes goal274.1 goal274.2.1 goal274.2.2 hole274 =
      true := by
  decide +kernel

/-- Goal of hole 275 of the hub size 7 presentation. -/
def goal275 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr79
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr56 (.cons
    .pr77 .pr69 (.cons .pr55 .pr69 (.cons .pr77 .pr79 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr69 .nil))))))))

/-- Hole 275 of the hub size 7 presentation. -/
def hole275 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 5 0 (.two 1 6 4 (.two 3 4 2 .nil))))))

theorem hole275_ok :
    checkScript theRedpart theDruleFork [] c2holes goal275.1 goal275.2.1 goal275.2.2 hole275 =
      true := by
  decide +kernel

/-- Goal of hole 276 of the hub size 7 presentation. -/
def goal276 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr79 .nil))))))), (.cons .pr55 .pr56 (.cons
    .pr77 .pr69 (.cons .pr55 .pr69 (.cons .pr77 .pr56 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons
    .pr77 .pr79 .nil))))))))

/-- Hole 276 of the hub size 7 presentation. -/
def hole276 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 5 0 (.two 1 6 3 (.two 3 4 3 .nil))))))

theorem hole276_ok :
    checkScript theRedpart theDruleFork [] c2holes goal276.1 goal276.2.1 goal276.2.2 hole276 =
      true := by
  decide +kernel

/-- The goals of the holes of part 7. -/
def part7Holes : List ScriptGoal :=
  [goal240, goal241, goal242, goal243, goal244, goal245, goal246, goal247, goal248, goal249,
    goal250, goal251, goal252, goal253, goal254, goal255, goal256, goal257, goal258, goal259,
    goal260, goal261, goal262, goal263, goal264, goal265, goal266, goal267, goal268, goal269,
    goal270, goal271, goal272, goal273, goal274, goal275, goal276]

theorem part7Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part7Holes, g.Holds := by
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
