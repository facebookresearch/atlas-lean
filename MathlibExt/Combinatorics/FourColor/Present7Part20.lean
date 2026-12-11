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
# Presentation for hub size 7, part 20

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 689 of the hub size 7 presentation. -/
def goal689 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr79 (.cons
    .pr67 .pr59 .nil))))))))

/-- Hole 689 of the hub size 7 presentation. -/
def hole689 : Script :=
  (.split .spoke 0 7 false false (.hubcap (.one 0 0 (.one 3 4 (.one 4 0 (.one 5 2 (.one 6 2 (.two 1
    2 2 .nil))))))) (.split .spoke 3 7 false false (.hubcap (.one 0 4 (.one 3 0 (.one 4 0 (.one 5 2
    (.one 6 2 (.two 1 2 2 .nil))))))) (.split .spoke 4 6 false false (.hubcap (.one 3 2 (.one 4 0
    (.two 1 2 2 (.two 0 5 5 (.two 0 6 5 (.two 5 6 3 .nil))))))) (.split .spoke 5 6 false false
    (.hubcap (.one 4 0 (.one 5 2 (.one 6 0 (.two 0 2 4 (.two 1 3 4 .nil)))))) (.split .spoke 6 6
    false false (.hubcap (.one 0 2 (.one 3 4 (.one 4 0 (.one 5 0 (.one 6 2 (.two 1 2 2 .nil)))))))
    (.split .hat 1 5 false false (.hubcap (.one 2 1 (.one 4 0 (.two 1 3 4 (.two 0 5 4 (.two 0 6 4
    (.two 5 6 3 .nil))))))) (.hubcap (.one 4 0 (.one 6 1 (.two 0 2 4 (.two 0 5 4 (.two 1 2 2 (.two
    1 3 4 (.two 3 5 5 .nil))))))))))))))

theorem hole689_ok :
    checkScript theRedpart theDruleFork [] c2holes goal689.1 goal689.2.1 goal689.2.2 hole689 =
      true := by
  decide +kernel

/-- Goal of hole 690 of the hub size 7 presentation. -/
def goal690 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 .nil))))))), (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons
    .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr79 .nil))))))))

/-- Hole 690 of the hub size 7 presentation. -/
def hole690 : Script :=
  (.similar 0 3 true)

theorem hole690_ok :
    checkScript theRedpart theDruleFork [] c2holes goal690.1 goal690.2.1 goal690.2.2 hole690 =
      true := by
  decide +kernel

/-- Goal of hole 691 of the hub size 7 presentation. -/
def goal691 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr89 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons
    .pr79 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 691 of the hub size 7 presentation. -/
def hole691 : Script :=
  (.split .spoke 6 6 false false (.similar 1 3 false) (.split .spoke 3 7 false false (.hubcap (.one
    0 0 (.one 1 2 (.one 2 2 (.one 3 0 (.one 4 2 (.two 5 6 4 .nil))))))) (.split .spoke 4 6 false
    false (.hubcap (.one 0 0 (.one 3 2 (.one 4 2 (.one 5 2 (.one 6 2 (.two 1 2 2 .nil)))))))
    (.split .spoke 5 6 false false (.hubcap (.one 0 0 (.one 3 4 (.one 4 0 (.one 5 4 (.one 6 0 (.two
    1 2 2 .nil))))))) (.split .hat 2 6 false false (.hubcap (.one 0 0 (.one 1 0 (.one 2 0 (.one 3 4
    (.one 4 2 (.two 5 6 4 .nil))))))) (.split .hat 3 5 false false (.hubcap (.one 0 0 (.two 1 2 2
    (.two 3 4 4 (.two 5 6 4 .nil))))) (.split .hat 4 6 false false (.hubcap (.one 0 0 (.one 3 2
    (.one 4 2 (.two 1 2 2 (.two 5 6 4 .nil)))))) (.split .hat 4 5 true false (.hubcap (.one 0 0
    (.one 1 1 (.one 2 2 (.two 3 6 4 (.two 4 5 3 .nil)))))) (.split .hat 5 5 false false (.hubcap
    (.one 0 0 (.two 1 2 2 (.two 3 4 5 (.two 5 6 3 .nil))))) (.hubcap (.one 0 0 (.one 3 2 (.one 4 1
    (.one 5 3 (.one 6 1 (.two 1 2 2 .nil))))))))))))))))

theorem hole691_ok :
    checkScript theRedpart theDruleFork [] c2holes goal691.1 goal691.2.1 goal691.2.2 hole691 =
      true := by
  decide +kernel

/-- Goal of hole 692 of the hub size 7 presentation. -/
def goal692 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr56
    (.cons .pr67 .pr56 .nil))))))))

/-- Hole 692 of the hub size 7 presentation. -/
def hole692 : Script :=
  (.similar 0 3 true)

theorem hole692_ok :
    checkScript theRedpart theDruleFork [] c2holes goal692.1 goal692.2.1 goal692.2.2 hole692 =
      true := by
  decide +kernel

/-- Goal of hole 693 of the hub size 7 presentation. -/
def goal693 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons .pr77 .pr56
    (.cons .pr67 .pr56 .nil))))))))

/-- Hole 693 of the hub size 7 presentation. -/
def hole693 : Script :=
  (.similar 4 4 false)

theorem hole693_ok :
    checkScript theRedpart theDruleFork [] c2holes goal693.1 goal693.2.1 goal693.2.2 hole693 =
      true := by
  decide +kernel

/-- Goal of hole 694 of the hub size 7 presentation. -/
def goal694 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr56
    (.cons .pr77 .pr56 .nil))))))))

/-- Hole 694 of the hub size 7 presentation. -/
def hole694 : Script :=
  (.similar 4 0 true)

theorem hole694_ok :
    checkScript theRedpart theDruleFork [] c2holes goal694.1 goal694.2.1 goal694.2.2 hole694 =
      true := by
  decide +kernel

/-- Goal of hole 695 of the hub size 7 presentation. -/
def goal695 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr79 (.cons .pr66 .pr69 (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr56
    (.cons .pr66 .pr56 .nil))))))))

/-- Hole 695 of the hub size 7 presentation. -/
def hole695 : Script :=
  (.hubcap (.one 2 1 (.one 4 0 (.one 6 0 (.two 0 5 5 (.two 1 3 4 .nil))))))

theorem hole695_ok :
    checkScript theRedpart theDruleFork [] c2holes goal695.1 goal695.2.1 goal695.2.2 hole695 =
      true := by
  decide +kernel

/-- Goal of hole 696 of the hub size 7 presentation. -/
def goal696 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr79 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr56 (.cons .pr66 .pr69 (.cons .pr77 .pr79 (.cons .pr66 .pr59 (.cons .pr77 .pr56
    (.cons .pr66 .pr56 .nil))))))))

/-- Hole 696 of the hub size 7 presentation. -/
def hole696 : Script :=
  (.hubcap (.one 1 1 (.one 4 0 (.one 6 0 (.two 0 2 4 (.two 3 5 5 .nil))))))

theorem hole696_ok :
    checkScript theRedpart theDruleFork [] c2holes goal696.1 goal696.2.1 goal696.2.2 hole696 =
      true := by
  decide +kernel

/-- Goal of hole 697 of the hub size 7 presentation. -/
def goal697 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr77 .pr59 (.cons .pr66 .pr66 (.cons .pr66 .pr69 (.cons .pr77
    .pr56 (.cons6 .pr59 .pr55 (.cons .pr77 .pr56 (.cons .pr66 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr66 (.cons .pr66 .pr69 (.cons .pr77 .pr56 (.cons6 .pr59 .pr55 (.cons .pr77 .pr56
    (.cons .pr66 .pr56 .nil))))))))

/-- Hole 697 of the hub size 7 presentation. -/
def hole697 : Script :=
  (.hubcap (.one 4 0 (.one 6 0 (.two 0 2 4 (.two 0 5 6 (.two 1 2 2 (.two 1 3 4 (.two 3 5 5
    .nil))))))))

theorem hole697_ok :
    checkScript theRedpart theDruleFork [] c2holes goal697.1 goal697.2.1 goal697.2.2 hole697 =
      true := by
  decide +kernel

/-- Goal of hole 698 of the hub size 7 presentation. -/
def goal698 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr69 (.cons .pr77
    .pr56 (.cons6 .pr59 .pr55 (.cons .pr77 .pr56 (.cons .pr66 .pr56 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr77 .pr56 (.cons6 .pr59 .pr55 (.cons .pr77 .pr56
    (.cons .pr66 .pr56 .nil))))))))

/-- Hole 698 of the hub size 7 presentation. -/
def hole698 : Script :=
  (.hubcap (.one 4 0 (.one 6 0 (.two 3 5 5 (.two 0 1 5 (.two 0 2 4 (.two 1 2 2 .nil)))))))

theorem hole698_ok :
    checkScript theRedpart theDruleFork [] c2holes goal698.1 goal698.2.1 goal698.2.2 hole698 =
      true := by
  decide +kernel

/-- Goal of hole 699 of the hub size 7 presentation. -/
def goal699 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr77 .pr59 (.cons .pr66 .pr66 (.cons .pr66 .pr69 (.cons .pr77
    .pr56 (.cons6 .pr59 .pr69 (.cons .pr77 .pr56 (.cons6 .pr56 .pr55 .nil))))))), (.cons .pr77
    .pr59 (.cons .pr66 .pr66 (.cons .pr66 .pr69 (.cons .pr77 .pr56 (.cons6 .pr59 .pr69 (.cons .pr77
    .pr56 (.cons6 .pr56 .pr55 .nil))))))))

/-- Hole 699 of the hub size 7 presentation. -/
def hole699 : Script :=
  (.hubcap (.one 0 2 (.one 2 1 (.one 4 0 (.one 5 3 (.one 6 0 (.two 1 3 4 .nil)))))))

theorem hole699_ok :
    checkScript theRedpart theDruleFork [] c2holes goal699.1 goal699.2.1 goal699.2.2 hole699 =
      true := by
  decide +kernel

/-- Goal of hole 700 of the hub size 7 presentation. -/
def goal700 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr79 (.cons .pr77
    .pr56 (.cons6 .pr59 .pr69 (.cons .pr77 .pr56 (.cons6 .pr56 .pr55 .nil))))))), (.cons .pr77
    .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr79 (.cons .pr77 .pr56 (.cons6 .pr59 .pr69 (.cons .pr77
    .pr56 (.cons6 .pr56 .pr55 .nil))))))))

/-- Hole 700 of the hub size 7 presentation. -/
def hole700 : Script :=
  (.hubcap (.one 0 3 (.one 1 0 (.one 2 0 (.one 3 4 (.one 4 0 (.one 5 3 (.one 6 0 .nil))))))))

theorem hole700_ok :
    checkScript theRedpart theDruleFork [] c2holes goal700.1 goal700.2.1 goal700.2.2 hole700 =
      true := by
  decide +kernel

/-- Goal of hole 701 of the hub size 7 presentation. -/
def goal701 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons .pr66 .pr69 (.cons .pr77
    .pr56 (.cons6 .pr59 .pr69 (.cons .pr77 .pr56 (.cons6 .pr56 .pr55 .nil))))))), (.cons .pr77
    .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr66 (.cons .pr77 .pr56 (.cons6 .pr59 .pr69 (.cons .pr77
    .pr56 (.cons6 .pr56 .pr55 .nil))))))))

/-- Hole 701 of the hub size 7 presentation. -/
def hole701 : Script :=
  (.split .hat 3 5 false false (.hubcap (.one 4 0 (.one 6 0 (.two 0 2 4 (.two 0 5 5 (.two 1 2 2
    (.two 1 3 4 (.two 3 5 6 .nil)))))))) (.hubcap (.one 4 0 (.one 6 0 (.two 0 5 5 (.two 1 2 2 (.two
    1 3 4 (.two 2 3 5 .nil))))))))

theorem hole701_ok :
    checkScript theRedpart theDruleFork [] c2holes goal701.1 goal701.2.1 goal701.2.2 hole701 =
      true := by
  decide +kernel

/-- Goal of hole 702 of the hub size 7 presentation. -/
def goal702 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr66 (.cons .pr66 .pr69 (.cons .pr77 .pr56 (.cons6 .pr59 .pr69 (.cons .pr77 .pr56
    (.cons6 .pr56 .pr69 .nil))))))))

/-- Hole 702 of the hub size 7 presentation. -/
def hole702 : Script :=
  (.split .hat 2 6 false false (.hubcap (.one 1 0 (.one 2 0 (.one 3 4 (.one 4 0 (.one 6 0 (.two 0 5
    6 .nil))))))) (.split .hat 3 5 false false (.hubcap (.one 4 0 (.one 6 0 (.two 0 2 4 (.two 0 5 6
    (.two 1 2 1 (.two 1 3 4 (.two 3 5 6 .nil)))))))) (.split .hat 4 6 false false (.hubcap (.one 3
    2 (.one 4 0 (.one 6 0 (.two 0 5 6 (.two 1 2 2 .nil)))))) (.split .hat 4 5 true false (.hubcap
    (.one 3 3 (.one 4 0 (.one 6 0 (.two 0 5 6 (.two 1 2 1 .nil)))))) (.split .hat 0 5 false false
    (.hubcap (.one 4 0 (.one 5 4 (.one 6 0 (.two 0 2 2 (.two 1 3 4 .nil)))))) (.split .fan1 1 5
    false false (.hubcap (.one 2 0 (.one 4 0 (.one 6 0 (.two 0 5 6 (.two 1 3 4 .nil)))))) (.hubcap
    (.one 0 2 (.one 1 0 (.one 2 1 (.one 3 2 (.one 4 0 (.one 5 4 (.one 6 0 .nil))))))))))))))

theorem hole702_ok :
    checkScript theRedpart theDruleFork [] c2holes goal702.1 goal702.2.1 goal702.2.2 hole702 =
      true := by
  decide +kernel

/-- Goal of hole 703 of the hub size 7 presentation. -/
def goal703 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons
    .pr77 .pr66 (.cons6 .pr59 .pr69 (.cons .pr77 .pr56 (.cons6 .pr56 .pr69 .nil))))))))

/-- Hole 703 of the hub size 7 presentation. -/
def hole703 : Script :=
  (.similar 0 3 true)

theorem hole703_ok :
    checkScript theRedpart theDruleFork [] c2holes goal703.1 goal703.2.1 goal703.2.2 hole703 =
      true := by
  decide +kernel

/-- Goal of hole 704 of the hub size 7 presentation. -/
def goal704 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr77 .pr59
    (.cons .pr66 .pr55 (.cons .pr66 .pr69 (.cons7 .pr55 .pr69 .pr59 (.cons6 .pr59 .pr69 (.cons
    .pr77 .pr56 (.cons6 .pr56 .pr69 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr55 (.cons .pr66
    .pr69 (.cons7 .pr55 .pr69 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr56 (.cons6 .pr56 .pr69
    .nil))))))))

/-- Hole 704 of the hub size 7 presentation. -/
def hole704 : Script :=
  (.split .hat 2 6 false false (.hubcap (.one 0 4 (.one 1 0 (.one 2 0 (.one 4 0 (.one 6 0 (.two 3 5
    6 .nil))))))) (.split .hat 4 6 false false (.hubcap (.one 3 1 (.one 4 0 (.one 5 4 (.one 6 0
    (.two 0 1 5 (.two 0 2 4 (.two 1 2 2 .nil)))))))) (.split .hat 0 6 false false (.hubcap (.one 0
    2 (.one 4 0 (.one 6 0 (.two 1 2 2 (.two 3 5 6 .nil)))))) (.split .fan1 1 6 true false (.hubcap
    (.one 1 0 (.one 4 0 (.one 6 0 (.two 0 2 4 (.two 3 5 6 .nil)))))) (.split .hat 4 5 true false
    (.hubcap (.one 2 0 (.one 4 0 (.one 6 0 (.two 0 1 4 (.two 3 5 6 .nil)))))) (.split .hat 5 5
    false false (.hubcap (.one 1 2 (.one 2 0 (.one 3 2 (.one 4 0 (.one 6 0 (.two 0 5 6 .nil)))))))
    (.split .hat 6 5 true false (.hubcap (.one 0 4 (.one 2 0 (.one 4 0 (.one 5 3 (.one 6 0 (.two 1
    3 3 .nil))))))) (.split .hat 0 5 false false (.hubcap (.one 2 0 (.one 3 2 (.one 4 0 (.one 5 4
    (.one 6 0 (.two 0 1 4 .nil))))))) (.hubcap (.one 0 3 (.one 2 0 (.one 4 0 (.one 5 4 (.one 6 0
    (.two 1 3 3 .nil)))))))))))))))

theorem hole704_ok :
    checkScript theRedpart theDruleFork [] c2holes goal704.1 goal704.2.1 goal704.2.2 hole704 =
      true := by
  decide +kernel

/-- Goal of hole 705 of the hub size 7 presentation. -/
def goal705 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr55 (.cons .pr66 .pr69
    (.cons7 .pr55 .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr56 (.cons6 .pr56 .pr69
    .nil))))))))

/-- Hole 705 of the hub size 7 presentation. -/
def hole705 : Script :=
  (.split .fan2 0 5 true false .reducible (.split .hat 2 6 false false (.hubcap (.one 1 0 (.one 2 0
    (.one 3 4 (.one 4 0 (.one 6 0 (.two 0 5 6 .nil))))))) (.split .hat 4 6 false false (.hubcap
    (.one 3 2 (.one 4 0 (.one 6 0 (.two 0 5 6 (.two 1 2 2 .nil)))))) (.split .hat 6 5 false false
    (.hubcap (.one 4 0 (.one 5 2 (.one 6 0 (.two 0 2 4 (.two 1 3 4 .nil)))))) (.split .hat 0 6
    false false (.hubcap (.one 0 1 (.one 4 0 (.one 5 4 (.one 6 0 (.two 1 2 2 (.two 1 3 4 (.two 2 3
    5 .nil)))))))) (.split .fan1 1 6 false false (.hubcap (.one 2 0 (.one 4 0 (.one 6 0 (.two 0 5 6
    (.two 1 3 4 .nil)))))) (.split .fan1 1 5 true false (.hubcap (.one 0 1 (.one 1 0 (.one 2 2
    (.one 3 3 (.one 4 0 (.one 5 4 (.one 6 0 .nil)))))))) (.split .fan1 2 6 true false .reducible
    (.split .fan2 3 5 true false .reducible (.hubcap (.one 1 0 (.one 2 1 (.one 3 3 (.one 4 0 (.one
    6 0 (.two 0 5 6 .nil))))))))))))))))

theorem hole705_ok :
    checkScript theRedpart theDruleFork [] c2holes goal705.1 goal705.2.1 goal705.2.2 hole705 =
      true := by
  decide +kernel

/-- Goal of hole 706 of the hub size 7 presentation. -/
def goal706 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons6 .pr69 .pr55 (.cons
    .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr66 (.cons .pr77 .pr56 .nil))))))), (.cons .pr77
    .pr59 (.cons .pr66 .pr59 (.cons6 .pr69 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66
    .pr66 (.cons .pr77 .pr56 .nil))))))))

/-- Hole 706 of the hub size 7 presentation. -/
def hole706 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.one 6 2 (.two 1 3 4 (.two 4 5 2 .nil))))))

theorem hole706_ok :
    checkScript theRedpart theDruleFork [] c2holes goal706.1 goal706.2.1 goal706.2.2 hole706 =
      true := by
  decide +kernel

/-- Goal of hole 707 of the hub size 7 presentation. -/
def goal707 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr77 .pr79 (.cons .pr66 .pr59 (.cons6 .pr69 .pr55 (.cons
    .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr66 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77
    .pr79 (.cons .pr66 .pr59 (.cons6 .pr69 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66
    .pr66 (.cons .pr66 .pr56 .nil))))))))

/-- Hole 707 of the hub size 7 presentation. -/
def hole707 : Script :=
  (.hubcap (.one 2 0 (.two 0 6 3 (.two 1 3 4 (.two 4 5 3 .nil)))))

theorem hole707_ok :
    checkScript theRedpart theDruleFork [] c2holes goal707.1 goal707.2.1 goal707.2.2 hole707 =
      true := by
  decide +kernel

/-- Goal of hole 708 of the hub size 7 presentation. -/
def goal708 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons6 .pr79 .pr55 (.cons
    .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr66 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77
    .pr56 (.cons .pr66 .pr59 (.cons6 .pr79 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66
    .pr66 (.cons .pr66 .pr56 .nil))))))))

/-- Hole 708 of the hub size 7 presentation. -/
def hole708 : Script :=
  (.split .spoke 4 6 false false (.similar 1 4 false) (.split .hat 1 5 false false (.hubcap (.one 1
    0 (.one 2 0 (.one 3 3 (.two 0 6 4 (.two 4 5 3 .nil)))))) (.split .hat 3 5 false false (.hubcap
    (.one 0 4 (.one 1 0 (.one 2 0 (.one 3 2 (.one 6 1 (.two 4 5 3 .nil))))))) (.hubcap (.one 1 0
    (.one 2 0 (.one 3 3 (.one 4 1 (.one 6 1 (.two 0 5 5 .nil))))))))))

theorem hole708_ok :
    checkScript theRedpart theDruleFork [] c2holes goal708.1 goal708.2.1 goal708.2.2 hole708 =
      true := by
  decide +kernel

/-- Goal of hole 709 of the hub size 7 presentation. -/
def goal709 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons6 .pr69 .pr55 (.cons
    .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr66 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77
    .pr56 (.cons .pr66 .pr59 (.cons6 .pr66 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66
    .pr66 (.cons .pr66 .pr56 .nil))))))))

/-- Hole 709 of the hub size 7 presentation. -/
def hole709 : Script :=
  (.split .fan1 1 5 true false .reducible (.split .spoke 4 6 false false (.hubcap (.one 1 2 (.one 2
    0 (.one 3 2 (.one 4 1 (.two 0 5 4 (.two 0 6 4 (.two 5 6 3 .nil)))))))) (.split .hat 1 6 false
    false (.hubcap (.one 1 2 (.one 2 0 (.one 3 2 (.two 0 6 3 (.two 4 5 3 .nil)))))) (.split .hat 3
    5 false false (.hubcap (.one 1 1 (.one 2 0 (.one 3 2 (.two 0 6 4 (.two 4 5 3 .nil)))))) (.split
    .hat 4 5 true false .reducible (.split .hat 1 5 true false (.hubcap (.one 1 2 (.one 2 0 (.one 3
    2 (.one 4 1 (.one 6 1 (.two 0 5 4 .nil))))))) (.split .hat 6 5 false false (.hubcap (.one 1 2
    (.one 2 0 (.one 3 2 (.two 0 4 4 (.two 5 6 2 .nil)))))) (.hubcap (.one 0 2 (.one 1 2 (.one 2 0
    (.one 3 1 (.one 4 2 (.two 5 6 3 .nil))))))))))))))

theorem hole709_ok :
    checkScript theRedpart theDruleFork [] c2holes goal709.1 goal709.2.1 goal709.2.2 hole709 =
      true := by
  decide +kernel

/-- Goal of hole 710 of the hub size 7 presentation. -/
def goal710 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr79 (.cons .pr59 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr59 (.cons6 .pr69 .pr69 (.cons .pr77 .pr79 (.cons .pr67 .pr59 (.cons .pr66 .pr66
    (.cons .pr67 .pr56 .nil))))))))

/-- Hole 710 of the hub size 7 presentation. -/
def hole710 : Script :=
  (.hubcap (.one 1 0 (.two 0 2 4 (.two 3 6 3 (.two 4 5 3 .nil)))))

theorem hole710_ok :
    checkScript theRedpart theDruleFork [] c2holes goal710.1 goal710.2.1 goal710.2.2 hole710 =
      true := by
  decide +kernel

/-- Goal of hole 711 of the hub size 7 presentation. -/
def goal711 : ScriptGoal :=
  ([(.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59
    (.cons .pr66 .pr59 (.cons6 .pr69 .pr69 (.cons .pr77 .pr56 (.cons .pr77 .pr59 (.cons .pr66 .pr66
    (.cons .pr67 .pr56 .nil))))))))

/-- Hole 711 of the hub size 7 presentation. -/
def hole711 : Script :=
  (.split .spoke 6 6 false false (.similar 4 3 false) (.split .hat 2 6 false false (.similar 1 4
    false) (.split .hat 6 5 true false (.similar 3 4 false) (.hubcap (.one 1 1 (.one 3 2 (.one 4 1
    (.two 0 2 4 (.two 5 6 2 .nil)))))))))

theorem hole711_ok :
    checkScript theRedpart theDruleFork [] c2holes goal711.1 goal711.2.1 goal711.2.2 hole711 =
      true := by
  decide +kernel

/-- Goal of hole 712 of the hub size 7 presentation. -/
def goal712 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr77 .pr59
    (.cons .pr66 .pr59 (.cons6 .pr69 .pr69 (.cons .pr77 .pr56 (.cons6 .pr59 .pr55 (.cons .pr66
    .pr66 (.cons .pr67 .pr56 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons6 .pr69 .pr69
    (.cons .pr77 .pr56 (.cons6 .pr59 .pr55 (.cons .pr66 .pr66 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 712 of the hub size 7 presentation. -/
def hole712 : Script :=
  (.hubcap (.one 4 0 (.two 0 6 4 (.two 1 2 2 (.two 3 5 4 .nil)))))

theorem hole712_ok :
    checkScript theRedpart theDruleFork [] c2holes goal712.1 goal712.2.1 goal712.2.2 hole712 =
      true := by
  decide +kernel

/-- Goal of hole 713 of the hub size 7 presentation. -/
def goal713 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr79 (.cons6 .pr69 .pr69
    (.cons .pr77 .pr56 (.cons6 .pr59 .pr69 (.cons .pr66 .pr66 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 713 of the hub size 7 presentation. -/
def hole713 : Script :=
  (.split .spoke 6 6 false false (.similar 2 3 false) (.split .hat 2 6 false false (.hubcap (.one 0
    2 (.one 1 0 (.one 2 0 (.two 3 6 5 (.two 4 5 3 .nil)))))) (.split .hat 3 5 false false (.hubcap
    (.one 0 2 (.one 1 0 (.one 2 1 (.two 3 6 4 (.two 4 5 3 .nil)))))) (.hubcap (.two 0 6 3 (.two 4 5
    3 (.two 1 2 1 (.two 1 3 4 (.two 2 3 4 .nil)))))))))

theorem hole713_ok :
    checkScript theRedpart theDruleFork [] c2holes goal713.1 goal713.2.1 goal713.2.2 hole713 =
      true := by
  decide +kernel

/-- Goal of hole 714 of the hub size 7 presentation. -/
def goal714 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr69 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons6 .pr69 .pr69
    (.cons .pr77 .pr56 (.cons6 .pr59 .pr69 (.cons .pr66 .pr66 (.cons .pr67 .pr66 .nil))))))))

/-- Hole 714 of the hub size 7 presentation. -/
def hole714 : Script :=
  (.split .spoke 6 6 false false (.similar 0 3 true) (.split .hat 3 5 false false (.hubcap (.one 1
    0 (.two 0 2 4 (.two 3 4 4 (.two 5 6 2 .nil))))) (.split .hat 1 5 false false (.hubcap (.two 0 4
    4 (.two 5 6 2 (.two 1 2 1 (.two 1 3 4 (.two 2 3 4 .nil)))))) (.split .hat 2 6 false false
    (.hubcap (.one 1 0 (.one 2 0 (.one 4 1 (.two 0 3 7 (.two 5 6 2 .nil)))))) (.split .hat 4 5
    false false (.hubcap (.one 4 1 (.two 0 1 4 (.two 2 3 4 (.two 5 6 1 .nil))))) (.split .hat 0 5
    false false (.hubcap (.one 1 1 (.one 3 3 (.one 4 1 (.two 0 2 4 (.two 5 6 1 .nil)))))) (.hubcap
    (.one 0 3 (.one 3 3 (.one 4 1 (.two 1 2 1 (.two 5 6 2 .nil))))))))))))

theorem hole714_ok :
    checkScript theRedpart theDruleFork [] c2holes goal714.1 goal714.2.1 goal714.2.2 hole714 =
      true := by
  decide +kernel

/-- Goal of hole 715 of the hub size 7 presentation. -/
def goal715 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr69
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr56 (.cons6 .pr69 .pr69
    (.cons .pr77 .pr56 (.cons6 .pr59 .pr69 (.cons .pr66 .pr66 (.cons .pr67 .pr55 .nil))))))))

/-- Hole 715 of the hub size 7 presentation. -/
def hole715 : Script :=
  (.split .spoke 6 6 true false (.hubcap (.one 3 2 (.two 0 6 3 (.two 1 2 2 (.two 4 5 3 .nil)))))
    (.split .hat 1 5 false false (.similar 0 3 false) (.split .hat 2 6 false false (.similar 2 0
    true) (.split .hat 4 6 false false (.hubcap (.one 0 2 (.one 3 2 (.one 4 2 (.one 5 0 (.one 6 2
    (.two 1 2 2 .nil))))))) (.split .hat 3 5 false true (.split .hat 4 5 false false (.hubcap (.one
    0 2 (.one 1 0 (.one 2 2 (.one 3 2 (.one 4 2 (.one 5 0 (.one 6 2 .nil)))))))) (.split .fan1 0 5
    true false (.hubcap (.one 1 0 (.one 5 1 (.one 6 2 (.two 0 2 3 (.two 3 4 4 .nil)))))) (.split
    .fan1 1 5 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 1 (.one 5 1 (.one 6 2 (.two 3 4 4
    .nil))))))) (.split .fan1 3 5 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 2
    (.one 6 2 (.two 4 5 2 .nil))))))) (.split .fan1 4 6 false false (.hubcap (.one 0 2 (.one 1 0
    (.one 2 2 (.one 5 0 (.one 6 2 (.two 3 4 4 .nil))))))) (.hubcap (.one 0 2 (.one 1 0 (.one 2 2
    (.one 3 2 (.one 4 0 (.one 5 1 (.one 6 2 .nil))))))))))))) (.split .hat 4 5 false false
    (.similar 0 0 true) (.split .fan1 0 5 true false (.hubcap (.one 3 3 (.one 6 2 (.two 4 5 2 (.two
    0 1 2 (.two 0 2 3 (.two 1 2 2 .nil))))))) (.split .fan1 1 5 false false (.hubcap (.one 0 2
    (.one 3 3 (.one 6 2 (.two 1 2 1 (.two 4 5 2 .nil)))))) (.split .fan1 2 6 true false .reducible
    (.split .fan1 3 5 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.two 3 6 4 (.two 4 5 2
    .nil)))))) (.hubcap (.one 0 1 (.one 1 0 (.one 2 2 (.one 3 3 (.one 6 2 (.two 4 5 2
    .nil)))))))))))))))))

theorem hole715_ok :
    checkScript theRedpart theDruleFork [] c2holes goal715.1 goal715.2.1 goal715.2.2 hole715 =
      true := by
  decide +kernel

/-- Goal of hole 716 of the hub size 7 presentation. -/
def goal716 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr69 (.cons .pr59 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons
    .pr77 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr55 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 716 of the hub size 7 presentation. -/
def hole716 : Script :=
  (.split .spoke 4 6 false false (.similar 0 4 false) (.split .spoke 6 6 false false (.similar 4 3
    false) (.split .hat 6 5 false false (.similar 0 3 true) (.split .fan1 5 6 true false .reducible
    (.split .hat 1 5 false false (.hubcap (.one 4 1 (.one 5 3 (.one 6 1 (.two 0 2 2 (.two 1 3 3
    .nil)))))) (.hubcap (.one 0 1 (.one 3 2 (.one 4 1 (.one 5 3 (.one 6 1 (.two 1 2 2
    .nil))))))))))))

theorem hole716_ok :
    checkScript theRedpart theDruleFork [] c2holes goal716.1 goal716.2.1 goal716.2.2 hole716 =
      true := by
  decide +kernel

/-- Goal of hole 717 of the hub size 7 presentation. -/
def goal717 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 717 of the hub size 7 presentation. -/
def hole717 : Script :=
  (.similar 0 4 false)

theorem hole717_ok :
    checkScript theRedpart theDruleFork [] c2holes goal717.1 goal717.2.1 goal717.2.2 hole717 =
      true := by
  decide +kernel

/-- Goal of hole 718 of the hub size 7 presentation. -/
def goal718 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr69 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 718 of the hub size 7 presentation. -/
def hole718 : Script :=
  (.hubcap (.one 1 0 (.one 2 0 (.two 3 4 4 (.two 0 5 6 (.two 0 6 4 (.two 5 6 3 .nil)))))))

theorem hole718_ok :
    checkScript theRedpart theDruleFork [] c2holes goal718.1 goal718.2.1 goal718.2.2 hole718 =
      true := by
  decide +kernel

/-- Goal of hole 719 of the hub size 7 presentation. -/
def goal719 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr69 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr89 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 719 of the hub size 7 presentation. -/
def hole719 : Script :=
  (.hubcap (.one 5 0 (.one 6 0 (.two 3 4 4 (.two 0 1 4 (.two 0 2 6 (.two 1 2 3 .nil)))))))

theorem hole719_ok :
    checkScript theRedpart theDruleFork [] c2holes goal719.1 goal719.2.1 goal719.2.2 hole719 =
      true := by
  decide +kernel

/-- Goal of hole 720 of the hub size 7 presentation. -/
def goal720 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons6 .pr55 .pr55
    (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr69 .pr59 (.cons .pr67 .pr59 (.cons6 .pr55 .pr55 (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons
    .pr69 .pr59 .nil))))))))

/-- Hole 720 of the hub size 7 presentation. -/
def hole720 : Script :=
  .reducible

theorem hole720_ok :
    checkScript theRedpart theDruleFork [] c2holes goal720.1 goal720.2.1 goal720.2.2 hole720 =
      true := by
  decide +kernel

/-- Goal of hole 721 of the hub size 7 presentation. -/
def goal721 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55
    (.cons6 .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil))))))), (.cons .pr79 .pr59
    (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr55 (.cons .pr67
    .pr59 (.cons .pr69 .pr59 .nil))))))))

/-- Hole 721 of the hub size 7 presentation. -/
def hole721 : Script :=
  .reducible

theorem hole721_ok :
    checkScript theRedpart theDruleFork [] c2holes goal721.1 goal721.2.1 goal721.2.2 hole721 =
      true := by
  decide +kernel

/-- Goal of hole 722 of the hub size 7 presentation. -/
def goal722 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons
    .pr69 .pr59 (.cons .pr67 .pr59 (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr69 .pr59 .nil))))))))

/-- Hole 722 of the hub size 7 presentation. -/
def hole722 : Script :=
  (.hubcap (.one 0 0 (.one 1 1 (.one 2 2 (.one 3 1 (.one 4 3 (.two 5 6 3 .nil)))))))

theorem hole722_ok :
    checkScript theRedpart theDruleFork [] c2holes goal722.1 goal722.2.1 goal722.2.2 hole722 =
      true := by
  decide +kernel

/-- Goal of hole 723 of the hub size 7 presentation. -/
def goal723 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr89 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons
    .pr89 .pr59 (.cons .pr67 .pr59 (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr69 .pr59 .nil))))))))

/-- Hole 723 of the hub size 7 presentation. -/
def hole723 : Script :=
  (.hubcap (.one 1 0 (.one 2 2 (.one 3 1 (.two 0 4 4 (.two 5 6 3 .nil))))))

theorem hole723_ok :
    checkScript theRedpart theDruleFork [] c2holes goal723.1 goal723.2.1 goal723.2.2 hole723 =
      true := by
  decide +kernel

/-- Goal of hole 724 of the hub size 7 presentation. -/
def goal724 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons
    .pr67 .pr59 (.cons .pr67 .pr59 (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr79 .pr59 .nil))))))))

/-- Hole 724 of the hub size 7 presentation. -/
def hole724 : Script :=
  (.hubcap (.one 2 2 (.one 3 1 (.one 4 3 (.two 0 1 2 (.two 5 6 2 .nil))))))

theorem hole724_ok :
    checkScript theRedpart theDruleFork [] c2holes goal724.1 goal724.2.1 goal724.2.2 hole724 =
      true := by
  decide +kernel

/-- Goal of hole 725 of the hub size 7 presentation. -/
def goal725 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr69 .pr55 .nil))))))), (.cons .pr77 .pr59 (.cons
    .pr67 .pr59 (.cons .pr67 .pr59 (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr55 .nil))))))))

/-- Hole 725 of the hub size 7 presentation. -/
def hole725 : Script :=
  .reducible

theorem hole725_ok :
    checkScript theRedpart theDruleFork [] c2holes goal725.1 goal725.2.1 goal725.2.2 hole725 =
      true := by
  decide +kernel

/-- Goal of hole 726 of the hub size 7 presentation. -/
def goal726 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons
    .pr77 .pr59 (.cons .pr67 .pr59 (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr69 .nil))))))))

/-- Hole 726 of the hub size 7 presentation. -/
def hole726 : Script :=
  (.hubcap (.one 1 1 (.one 3 1 (.two 0 4 4 (.two 2 5 4 (.two 2 6 2 (.two 5 6 3 .nil)))))))

theorem hole726_ok :
    checkScript theRedpart theDruleFork [] c2holes goal726.1 goal726.2.1 goal726.2.2 hole726 =
      true := by
  decide +kernel

/-- Goal of hole 727 of the hub size 7 presentation. -/
def goal727 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr69 .pr79 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons
    .pr66 .pr79 (.cons .pr67 .pr59 (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr69 .nil))))))))

/-- Hole 727 of the hub size 7 presentation. -/
def hole727 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 3 1 (.two 2 4 4 (.two 5 6 3 .nil))))))

theorem hole727_ok :
    checkScript theRedpart theDruleFork [] c2holes goal727.1 goal727.2.1 goal727.2.2 hole727 =
      true := by
  decide +kernel

/-- Goal of hole 728 of the hub size 7 presentation. -/
def goal728 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil))))))), (.cons .pr77 .pr59 (.cons
    .pr66 .pr56 (.cons .pr67 .pr59 (.cons6 .pr69 .pr55 (.cons6 .pr55 .pr69 (.cons .pr67 .pr59
    (.cons .pr66 .pr69 .nil))))))))

/-- Hole 728 of the hub size 7 presentation. -/
def hole728 : Script :=
  (.split .hat 5 5 false false (.hubcap (.one 1 0 (.one 2 2 (.one 3 1 (.one 4 2 (.one 6 0 (.two 0 5
    5 .nil))))))) (.split .fan1 4 6 true false .reducible (.split .spoke 5 6 true false (.hubcap
    (.one 1 0 (.one 3 1 (.one 4 3 (.two 0 2 3 (.two 5 6 3 .nil)))))) (.split .spoke 2 6 false false
    (.similar 0 2 false) (.split .hat 2 5 true false .reducible (.split .hat 1 5 false false
    (.hubcap (.one 0 4 (.one 1 0 (.one 3 1 (.one 4 2 (.one 6 0 (.two 2 5 3 .nil))))))) (.split .hat
    2 6 false false (.hubcap (.one 0 4 (.one 1 0 (.one 3 1 (.one 4 2 (.one 6 0 (.two 2 5 3
    .nil))))))) (.split .fan1 2 5 true false .reducible (.split .hat 3 6 false false (.hubcap (.one
    1 0 (.one 3 1 (.one 4 2 (.one 5 2 (.one 6 0 (.two 0 2 4 .nil))))))) (.hubcap (.one 0 4 (.one 1
    0 (.one 2 2 (.one 3 1 (.one 4 2 (.one 5 1 (.one 6 0 .nil)))))))))))))))))

theorem hole728_ok :
    checkScript theRedpart theDruleFork [] c2holes goal728.1 goal728.2.1 goal728.2.2 hole728 =
      true := by
  decide +kernel

/-- Goal of hole 729 of the hub size 7 presentation. -/
def goal729 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons
    .pr69 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr69 (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 729 of the hub size 7 presentation. -/
def hole729 : Script :=
  (.split .spoke 2 6 false false (.similar 0 6 false) (.split .spoke 1 6 false false (.hubcap (.one
    0 0 (.one 1 1 (.one 2 1 (.one 3 3 (.one 6 1 (.two 4 5 4 .nil))))))) (.split .spoke 5 6 false
    false (.hubcap (.one 0 2 (.one 4 1 (.one 6 0 (.two 1 2 3 (.two 3 5 4 .nil)))))) (.split .hat 2
    6 false false (.hubcap (.one 1 0 (.one 2 1 (.one 6 1 (.two 0 3 4 (.two 4 5 4 .nil)))))) (.split
    .fan1 2 5 true false .reducible (.split .spoke 0 7 false false (.hubcap (.one 0 0 (.one 6 1
    (.two 1 2 3 (.two 3 4 5 (.two 3 5 4 (.two 4 5 4 .nil))))))) (.split .hat 1 6 false false
    (.hubcap (.one 0 0 (.one 1 1 (.one 6 1 (.two 2 5 3 (.two 3 4 5 .nil)))))) (.split .hat 3 5 true
    false (.hubcap (.one 0 1 (.one 6 1 (.two 1 2 3 (.two 3 4 5 (.two 3 5 3 (.two 4 5 3 .nil)))))))
    (.split .hat 1 5 false false (.hubcap (.one 0 1 (.one 1 1 (.one 6 1 (.two 2 3 3 (.two 4 5 4
    .nil)))))) (.split .hat 2 5 true false (.hubcap (.one 0 2 (.one 1 1 (.one 6 1 (.two 2 3 3 (.two
    4 5 3 .nil)))))) (.split .spoke 6 7 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3
    2 (.one 6 0 (.two 4 5 4 .nil))))))) (.split .hat 5 5 false false (.hubcap (.one 0 2 (.one 1 0
    (.one 2 2 (.one 3 2 (.one 6 1 (.two 4 5 3 .nil))))))) (.hubcap (.one 0 2 (.one 1 0 (.one 2 2
    (.one 3 1 (.one 4 3 (.one 5 1 (.one 6 1 .nil))))))))))))))))))))

theorem hole729_ok :
    checkScript theRedpart theDruleFork [] c2holes goal729.1 goal729.2.1 goal729.2.2 hole729 =
      true := by
  decide +kernel

/-- Goal of hole 730 of the hub size 7 presentation. -/
def goal730 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr79
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 730 of the hub size 7 presentation. -/
def hole730 : Script :=
  (.similar 0 6 true)

theorem hole730_ok :
    checkScript theRedpart theDruleFork [] c2holes goal730.1 goal730.2.1 goal730.2.2 hole730 =
      true := by
  decide +kernel

/-- Goal of hole 731 of the hub size 7 presentation. -/
def goal731 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr79 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr66 .pr55 (.cons .pr77 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 731 of the hub size 7 presentation. -/
def hole731 : Script :=
  (.similar 1 2 false)

theorem hole731_ok :
    checkScript theRedpart theDruleFork [] c2holes goal731.1 goal731.2.1 goal731.2.2 hole731 =
      true := by
  decide +kernel

/-- Goal of hole 732 of the hub size 7 presentation. -/
def goal732 : ScriptGoal :=
  ([(.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr89 .pr59 (.cons .pr59
    .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr89 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons6 .pr59 .pr69
    (.cons .pr66 .pr55 (.cons .pr66 .pr59 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 732 of the hub size 7 presentation. -/
def hole732 : Script :=
  (.hubcap (.one 0 0 (.one 1 0 (.one 2 2 (.one 3 2 (.one 4 3 (.two 5 6 3 .nil)))))))

theorem hole732_ok :
    checkScript theRedpart theDruleFork [] c2holes goal732.1 goal732.2.1 goal732.2.2 hole732 =
      true := by
  decide +kernel

/-- The goals of the holes of part 20. -/
def part20Holes : List ScriptGoal :=
  [goal689, goal690, goal691, goal692, goal693, goal694, goal695, goal696, goal697, goal698,
    goal699, goal700, goal701, goal702, goal703, goal704, goal705, goal706, goal707, goal708,
    goal709, goal710, goal711, goal712, goal713, goal714, goal715, goal716, goal717, goal718,
    goal719, goal720, goal721, goal722, goal723, goal724, goal725, goal726, goal727, goal728,
    goal729, goal730, goal731, goal732]

theorem part20Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part20Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole689_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole690_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole691_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole692_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole693_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole694_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole695_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole696_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole697_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole698_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole699_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole700_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole701_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole702_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole703_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole704_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole705_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole706_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole707_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole708_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole709_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole710_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole711_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole712_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole713_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole714_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole715_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole716_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole717_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole718_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole719_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole720_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole721_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole722_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole723_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole724_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole725_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole726_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole727_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole728_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole729_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole730_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole731_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole732_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
