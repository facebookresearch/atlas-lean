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
# Presentation for hub size 7, part 15

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 499 of the hub size 7 presentation. -/
def goal499 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons
    .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 499 of the hub size 7 presentation. -/
def hole499 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.one 4 0 (.two 1 3 5 (.two 5 6 3 .nil))))))

theorem hole499_ok :
    checkScript theRedpart theDruleFork [] c2holes goal499.1 goal499.2.1 goal499.2.2 hole499 =
      true := by
  decide +kernel

/-- Goal of hole 500 of the hub size 7 presentation. -/
def goal500 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr59 (.cons
    .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr66 .pr55 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 500 of the hub size 7 presentation. -/
def hole500 : Script :=
  (.hubcap (.one 0 2 (.one 1 3 (.one 2 0 (.one 3 2 (.one 4 1 (.one 5 1 (.one 6 1 .nil))))))))

theorem hole500_ok :
    checkScript theRedpart theDruleFork [] c2holes goal500.1 goal500.2.1 goal500.2.2 hole500 =
      true := by
  decide +kernel

/-- Goal of hole 501 of the hub size 7 presentation. -/
def goal501 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons
    .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 501 of the hub size 7 presentation. -/
def hole501 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.one 3 1 (.two 1 6 6 (.two 4 5 1 .nil))))))

theorem hole501_ok :
    checkScript theRedpart theDruleFork [] c2holes goal501.1 goal501.2.1 goal501.2.2 hole501 =
      true := by
  decide +kernel

/-- Goal of hole 502 of the hub size 7 presentation. -/
def goal502 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr69 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr69 (.cons .pr66 .pr59 (.cons
    .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 502 of the hub size 7 presentation. -/
def hole502 : Script :=
  (.hubcap (.one 0 2 (.one 2 0 (.two 1 3 4 (.two 4 5 1 (.two 4 6 4 (.two 5 6 4 .nil)))))))

theorem hole502_ok :
    checkScript theRedpart theDruleFork [] c2holes goal502.1 goal502.2.1 goal502.2.2 hole502 =
      true := by
  decide +kernel

/-- Goal of hole 503 of the hub size 7 presentation. -/
def goal503 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons
    .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr66 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 503 of the hub size 7 presentation. -/
def hole503 : Script :=
  (.split .fan1 3 5 true false .reducible (.split .hat 2 6 false false (.hubcap (.one 0 2 (.one 2 0
    (.one 3 2 (.two 1 5 2 (.two 4 6 4 .nil)))))) (.split .hat 2 5 true false (.hubcap (.one 0 2
    (.one 1 3 (.one 2 0 (.one 3 2 (.one 6 2 (.two 4 5 1 .nil))))))) (.split .hat 4 6 false false
    (.hubcap (.one 0 2 (.one 1 3 (.one 2 0 (.one 3 1 (.one 5 0 (.two 4 6 4 .nil))))))) (.split .hat
    4 5 true false (.hubcap (.one 0 2 (.one 1 2 (.one 2 0 (.one 3 2 (.two 4 5 1 (.two 4 6 4 (.two 5
    6 4 .nil)))))))) (.split .hat 5 6 false false (.hubcap (.one 0 2 (.one 2 0 (.one 3 2 (.one 4 0
    (.one 5 0 (.two 1 6 6 .nil))))))) (.hubcap (.one 0 2 (.one 1 3 (.one 2 0 (.one 3 2 (.one 5 0
    (.two 4 6 3 .nil)))))))))))))

theorem hole503_ok :
    checkScript theRedpart theDruleFork [] c2holes goal503.1 goal503.2.1 goal503.2.2 hole503 =
      true := by
  decide +kernel

/-- Goal of hole 504 of the hub size 7 presentation. -/
def goal504 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55
    (.cons .pr77 .pr59 (.cons .pr69 .pr59 (.cons .pr77 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons6 .pr59 .pr55 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr69 .pr59
    (.cons .pr77 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55 .nil))))))))

/-- Hole 504 of the hub size 7 presentation. -/
def hole504 : Script :=
  .reducible

theorem hole504_ok :
    checkScript theRedpart theDruleFork [] c2holes goal504.1 goal504.2.1 goal504.2.2 hole504 =
      true := by
  decide +kernel

/-- Goal of hole 505 of the hub size 7 presentation. -/
def goal505 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr69 .pr59 (.cons
    .pr77 .pr55 (.cons .pr77 .pr59 (.cons .pr77 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 505 of the hub size 7 presentation. -/
def hole505 : Script :=
  (.hubcap (.one 0 3 (.one 2 0 (.one 4 0 (.two 1 3 3 (.two 5 6 4 .nil))))))

theorem hole505_ok :
    checkScript theRedpart theDruleFork [] c2holes goal505.1 goal505.2.1 goal505.2.2 hole505 =
      true := by
  decide +kernel

/-- Goal of hole 506 of the hub size 7 presentation. -/
def goal506 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr69 .pr59 (.cons
    .pr77 .pr55 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 506 of the hub size 7 presentation. -/
def hole506 : Script :=
  (.split .hat 1 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 0 (.one 3 3 (.one 4 0 (.one 5 2
    (.one 6 2 .nil)))))))) (.split .hat 1 5 true false (.hubcap (.one 0 3 (.one 2 0 (.one 3 2 (.one
    4 0 (.one 6 3 (.two 1 5 2 .nil))))))) (.split .hat 5 5 true false (.similar 0 6 true) (.hubcap
    (.one 0 3 (.one 1 1 (.one 2 0 (.one 4 0 (.one 6 2 (.two 3 5 4 .nil))))))))))

theorem hole506_ok :
    checkScript theRedpart theDruleFork [] c2holes goal506.1 goal506.2.1 goal506.2.2 hole506 =
      true := by
  decide +kernel

/-- Goal of hole 507 of the hub size 7 presentation. -/
def goal507 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr59 (.cons .pr69 .pr59 (.cons
    .pr77 .pr55 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 507 of the hub size 7 presentation. -/
def hole507 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 3 (.one 2 0 (.two 3 4 1 (.two 1 5 3 (.two 1 6 5
    (.two 5 6 5 .nil))))))) (.split .spoke 4 6 true false .reducible (.split .hat 2 5 true false
    .reducible (.split .hat 1 5 false false (.hubcap (.one 0 3 (.one 2 0 (.one 4 0 (.two 1 3 2
    (.two 5 6 5 .nil)))))) (.hubcap (.one 0 3 (.one 2 0 (.one 3 1 (.one 4 0 (.two 1 5 3 (.two 1 6 5
    (.two 5 6 5 .nil))))))))))))

theorem hole507_ok :
    checkScript theRedpart theDruleFork [] c2holes goal507.1 goal507.2.1 goal507.2.2 hole507 =
      true := by
  decide +kernel

/-- Goal of hole 508 of the hub size 7 presentation. -/
def goal508 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr69 .pr59 (.cons
    .pr66 .pr55 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 508 of the hub size 7 presentation. -/
def hole508 : Script :=
  (.split .fan1 3 6 true false .reducible (.split .spoke 5 6 true false (.hubcap (.one 0 2 (.one 3
    1 (.one 5 0 (.two 1 2 2 (.two 4 6 5 .nil)))))) (.split .spoke 6 6 false false (.hubcap (.one 0
    2 (.two 1 2 2 (.two 3 4 3 (.two 5 6 3 .nil))))) (.split .fan1 6 5 true false .reducible (.split
    .spoke 2 6 true false (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 1 (.one 4 1 (.one 5 0
    (.one 6 3 .nil)))))))) (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 3 0 (.one 6 3
    (.two 1 2 2 (.two 4 5 2 .nil)))))) (.hubcap (.one 0 3 (.one 3 2 (.one 4 1 (.one 5 (-1) (.one 6
    3 (.two 1 2 2 .nil)))))))))))))

theorem hole508_ok :
    checkScript theRedpart theDruleFork [] c2holes goal508.1 goal508.2.1 goal508.2.2 hole508 =
      true := by
  decide +kernel

/-- Goal of hole 509 of the hub size 7 presentation. -/
def goal509 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr55 (.cons .pr56 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr66 .pr59 (.cons
    .pr66 .pr55 (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 509 of the hub size 7 presentation. -/
def hole509 : Script :=
  (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.two 3 4 3 (.two 5 6 3 .nil))))))

theorem hole509_ok :
    checkScript theRedpart theDruleFork [] c2holes goal509.1 goal509.2.1 goal509.2.2 hole509 =
      true := by
  decide +kernel

/-- Goal of hole 510 of the hub size 7 presentation. -/
def goal510 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr79 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr79 .pr59 (.cons
    .pr66 .pr55 (.cons .pr77 .pr69 (.cons .pr67 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 510 of the hub size 7 presentation. -/
def hole510 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 0 (.one 5 0 (.two 4 6 5 .nil)))))))

theorem hole510_ok :
    checkScript theRedpart theDruleFork [] c2holes goal510.1 goal510.2.1 goal510.2.2 hole510 =
      true := by
  decide +kernel

/-- Goal of hole 511 of the hub size 7 presentation. -/
def goal511 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr79 .pr59 (.cons
    .pr66 .pr55 (.cons .pr66 .pr69 (.cons .pr67 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 511 of the hub size 7 presentation. -/
def hole511 : Script :=
  (.split .spoke 5 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.two 3 4 2 (.two 5 6 3
    .nil)))))) (.split .hat 4 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 0 (.one
    4 1 (.two 5 6 4 .nil))))))) (.split .hat 5 5 false false (.hubcap (.one 0 2 (.one 5 0 (.one 6 4
    (.two 1 2 2 (.two 3 4 2 .nil)))))) (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 5 1 (.one 6 1
    (.two 3 4 3 .nil))))))))))

theorem hole511_ok :
    checkScript theRedpart theDruleFork [] c2holes goal511.1 goal511.2.1 goal511.2.2 hole511 =
      true := by
  decide +kernel

/-- Goal of hole 512 of the hub size 7 presentation. -/
def goal512 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55
    (.cons .pr77 .pr55 (.cons .pr69 .pr59 (.cons .pr66 .pr55 (.cons .pr67 .pr69 (.cons .pr67 .pr59
    (.cons6 .pr59 .pr55 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr69 .pr59
    (.cons .pr66 .pr55 (.cons .pr67 .pr69 (.cons .pr67 .pr59 (.cons6 .pr59 .pr55 .nil))))))))

/-- Hole 512 of the hub size 7 presentation. -/
def hole512 : Script :=
  .reducible

theorem hole512_ok :
    checkScript theRedpart theDruleFork [] c2holes goal512.1 goal512.2.1 goal512.2.2 hole512 =
      true := by
  decide +kernel

/-- Goal of hole 513 of the hub size 7 presentation. -/
def goal513 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr55 (.cons .pr89 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr89 .pr59 (.cons
    .pr66 .pr55 (.cons .pr67 .pr69 (.cons .pr77 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 513 of the hub size 7 presentation. -/
def hole513 : Script :=
  (.hubcap (.one 0 3 (.one 2 0 (.one 6 3 (.two 1 5 2 (.two 3 4 2 .nil))))))

theorem hole513_ok :
    checkScript theRedpart theDruleFork [] c2holes goal513.1 goal513.2.1 goal513.2.2 hole513 =
      true := by
  decide +kernel

/-- Goal of hole 514 of the hub size 7 presentation. -/
def goal514 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr67 .pr59 (.cons
    .pr66 .pr55 (.cons .pr67 .pr69 (.cons .pr77 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 514 of the hub size 7 presentation. -/
def hole514 : Script :=
  (.split .spoke 2 6 true false (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 5 0 (.one 6 3 (.two 3
    4 2 .nil))))))) (.split .fan1 1 5 true false .reducible (.split .fan2 2 5 true false .reducible
    (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 0 (.one 4 1 (.one
    5 1 (.one 6 3 .nil)))))))) (.split .hat 5 5 true false .reducible (.split .hat 4 6 false false
    (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 0 (.one 4 0 (.one 5 1 (.one 6 3 .nil))))))))
    (.split .hat 6 5 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 5 0 (.one 6 3 (.two 3
    4 2 .nil))))))) (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 5 1 (.one 6 3 (.two 3 4 1
    .nil))))))))))))))

theorem hole514_ok :
    checkScript theRedpart theDruleFork [] c2holes goal514.1 goal514.2.1 goal514.2.2 hole514 =
      true := by
  decide +kernel

/-- Goal of hole 515 of the hub size 7 presentation. -/
def goal515 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons .pr69 .pr59 (.cons
    .pr66 .pr55 (.cons .pr67 .pr69 (.cons .pr66 .pr59 (.cons6 .pr59 .pr69 .nil))))))))

/-- Hole 515 of the hub size 7 presentation. -/
def hole515 : Script :=
  (.split .spoke 2 7 false false (.hubcap (.one 0 3 (.one 2 0 (.one 3 0 (.one 4 1 (.two 1 5 3 (.two
    1 6 5 (.two 5 6 5 .nil)))))))) (.split .fan1 1 5 true false .reducible (.split .spoke 4 6 false
    false (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.two 3 4 0 (.two 5 6 5 .nil)))))) (.hubcap (.one
    0 3 (.one 1 1 (.one 2 1 (.one 3 0 (.one 4 0 (.two 5 6 5 .nil))))))))))

theorem hole515_ok :
    checkScript theRedpart theDruleFork [] c2holes goal515.1 goal515.2.1 goal515.2.2 hole515 =
      true := by
  decide +kernel

/-- Goal of hole 516 of the hub size 7 presentation. -/
def goal516 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr69 (.cons .pr69 .pr59 (.cons
    .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 516 of the hub size 7 presentation. -/
def hole516 : Script :=
  (.similar 0 6 true)

theorem hole516_ok :
    checkScript theRedpart theDruleFork [] c2holes goal516.1 goal516.2.1 goal516.2.2 hole516 =
      true := by
  decide +kernel

/-- Goal of hole 517 of the hub size 7 presentation. -/
def goal517 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr56 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr69 (.cons .pr69 .pr59 (.cons
    .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr66 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 517 of the hub size 7 presentation. -/
def hole517 : Script :=
  (.split .spoke 2 7 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 0 (.two 3 6 4 (.two 4 5 2
    .nil)))))) (.split .spoke 6 6 false false (.split .spoke 2 6 false false (.hubcap (.one 0 2
    (.one 1 0 (.one 2 2 (.one 5 0 (.one 6 4 (.two 3 4 2 .nil))))))) (.hubcap (.one 0 2 (.one 1 0
    (.one 4 2 (.one 5 0 (.one 6 3 (.two 2 3 3 .nil)))))))) (.split .hat 4 5 true false .reducible
    (.split .fan1 6 5 true false .reducible (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one
    1 0 (.one 4 (-1) (.two 2 3 3 (.two 5 6 5 .nil)))))) (.hubcap (.one 0 3 (.one 1 0 (.one 2 2
    (.one 3 0 (.one 4 0 (.two 5 6 5 .nil))))))))))))

theorem hole517_ok :
    checkScript theRedpart theDruleFork [] c2holes goal517.1 goal517.2.1 goal517.2.2 hole517 =
      true := by
  decide +kernel

/-- Goal of hole 518 of the hub size 7 presentation. -/
def goal518 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr69 (.cons .pr69 .pr59 (.cons
    .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr77 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 518 of the hub size 7 presentation. -/
def hole518 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 0 2 (.two 1 2 2 (.two 3 4 3 (.two 5 6 3 .nil)))))
    (.split .hat 2 5 true false .reducible (.split .spoke 4 6 false false (.hubcap (.one 0 2 (.one
    1 0 (.one 4 2 (.one 5 0 (.one 6 3 (.two 2 3 3 .nil))))))) (.split .hat 4 5 false false (.hubcap
    (.one 0 2 (.one 1 0 (.one 2 2 (.two 3 4 3 (.two 5 6 3 .nil)))))) (.hubcap (.one 0 2 (.one 1 0
    (.one 2 1 (.one 3 3 (.one 4 1 (.two 5 6 3 .nil)))))))))))

theorem hole518_ok :
    checkScript theRedpart theDruleFork [] c2holes goal518.1 goal518.2.1 goal518.2.2 hole518 =
      true := by
  decide +kernel

/-- Goal of hole 519 of the hub size 7 presentation. -/
def goal519 : ScriptGoal :=
  ([(.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr55 (.cons .pr77 .pr69 (.cons .pr69 .pr59 (.cons
    .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr77 .pr69 (.cons .pr66 .pr59 .nil))))))))

/-- Hole 519 of the hub size 7 presentation. -/
def hole519 : Script :=
  (.split .fan1 6 5 true false .reducible (.split .spoke 2 7 false false (.hubcap (.one 0 3 (.one 1
    1 (.one 2 0 (.one 6 2 (.two 3 4 3 (.two 3 5 3 (.two 4 5 3 .nil)))))))) (.split .spoke 2 6 false
    false (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 3 0 (.one 6 2
    (.two 4 5 3 .nil))))))) (.split .hat 4 6 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 2
    (.one 3 0 (.one 4 0 (.one 5 2 (.one 6 2 .nil)))))))) (.split .hat 4 5 true false (.hubcap (.one
    0 3 (.one 1 0 (.one 2 2 (.one 3 2 (.one 4 1 (.one 5 0 (.one 6 2 .nil)))))))) (.split .hat 5 6
    true false (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 3 1 (.one 6 2 (.two 4 5 2 .nil)))))))
    (.split .hat 6 5 false false (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 5 1 (.one 6 2 (.two 3
    4 2 .nil))))))) (.hubcap (.one 0 3 (.one 1 0 (.one 2 2 (.one 5 2 (.one 6 2 (.two 3 4 1
    .nil)))))))))))) (.split .hat 2 5 true false .reducible (.split .spoke 4 6 false false (.hubcap
    (.one 0 3 (.one 1 0 (.one 4 1 (.one 5 1 (.one 6 2 (.two 2 3 3 .nil))))))) (.hubcap (.one 0 3
    (.one 1 0 (.one 6 2 (.two 2 4 2 (.two 3 5 3 .nil)))))))))))

theorem hole519_ok :
    checkScript theRedpart theDruleFork [] c2holes goal519.1 goal519.2.1 goal519.2.2 hole519 =
      true := by
  decide +kernel

/-- Goal of hole 520 of the hub size 7 presentation. -/
def goal520 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons .pr66 .pr69 (.cons .pr69 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr67 .pr55 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 520 of the hub size 7 presentation. -/
def hole520 : Script :=
  (.similar 1 6 true)

theorem hole520_ok :
    checkScript theRedpart theDruleFork [] c2holes goal520.1 goal520.2.1 goal520.2.2 hole520 =
      true := by
  decide +kernel

/-- Goal of hole 521 of the hub size 7 presentation. -/
def goal521 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons6 .pr66 .pr55 (.cons .pr69 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr66 .pr55 (.cons .pr69 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr67 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 521 of the hub size 7 presentation. -/
def hole521 : Script :=
  .reducible

theorem hole521_ok :
    checkScript theRedpart theDruleFork [] c2holes goal521.1 goal521.2.1 goal521.2.2 hole521 =
      true := by
  decide +kernel

/-- Goal of hole 522 of the hub size 7 presentation. -/
def goal522 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons6 .pr69 .pr55 (.cons .pr89 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr79 .pr55 (.cons .pr89 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr67 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 522 of the hub size 7 presentation. -/
def hole522 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 (-1) (.two 3 4 2 (.two 5 6 5
    .nil)))))) (.split .spoke 4 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 (-1) (.one 3 0
    (.one 4 2 (.two 5 6 5 .nil))))))) (.split .spoke 5 6 false false (.hubcap (.one 1 1 (.one 2
    (-1) (.two 0 6 5 (.two 3 4 3 (.two 3 5 4 (.two 4 5 4 .nil))))))) (.hubcap (.one 0 3 (.one 1 1
    (.one 2 (-1) (.one 3 1 (.one 6 4 (.two 4 5 2 .nil))))))))))

theorem hole522_ok :
    checkScript theRedpart theDruleFork [] c2holes goal522.1 goal522.2.1 goal522.2.2 hole522 =
      true := by
  decide +kernel

/-- Goal of hole 523 of the hub size 7 presentation. -/
def goal523 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons6 .pr69 .pr55 (.cons .pr69 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr79 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr79 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr67 .pr69 (.cons .pr67 .pr79 .nil))))))))

/-- Hole 523 of the hub size 7 presentation. -/
def hole523 : Script :=
  (.split .spoke 2 6 false false (.hubcap (.one 1 1 (.one 5 1 (.one 6 2 (.two 0 2 3 (.two 3 4 3
    .nil)))))) (.split .spoke 3 6 false false (.hubcap (.one 0 3 (.one 1 2 (.one 6 2 (.two 2 3 2
    (.two 4 5 1 .nil)))))) (.hubcap (.one 1 1 (.one 3 1 (.one 4 1 (.one 5 1 (.one 6 2 (.two 0 2 4
    .nil)))))))))

theorem hole523_ok :
    checkScript theRedpart theDruleFork [] c2holes goal523.1 goal523.2.1 goal523.2.2 hole523 =
      true := by
  decide +kernel

/-- Goal of hole 524 of the hub size 7 presentation. -/
def goal524 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons6 .pr69 .pr55 (.cons .pr79 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr79 (.cons .pr67 .pr69 (.cons .pr67 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr79 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr79 (.cons
    .pr67 .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 524 of the hub size 7 presentation. -/
def hole524 : Script :=
  (.hubcap (.one 1 1 (.one 3 0 (.one 4 1 (.two 0 2 3 (.two 5 6 5 .nil))))))

theorem hole524_ok :
    checkScript theRedpart theDruleFork [] c2holes goal524.1 goal524.2.1 goal524.2.2 hole524 =
      true := by
  decide +kernel

/-- Goal of hole 525 of the hub size 7 presentation. -/
def goal525 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons6 .pr69 .pr55 (.cons .pr79 .pr59
    (.cons .pr66 .pr55 (.cons .pr67 .pr59 (.cons .pr66 .pr69 (.cons .pr67 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr79 .pr55 (.cons .pr77 .pr59 (.cons .pr66 .pr55 (.cons .pr67 .pr56 (.cons
    .pr66 .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 525 of the hub size 7 presentation. -/
def hole525 : Script :=
  (.hubcap (.one 1 1 (.two 0 2 3 (.two 3 6 4 (.two 4 5 2 .nil)))))

theorem hole525_ok :
    checkScript theRedpart theDruleFork [] c2holes goal525.1 goal525.2.1 goal525.2.2 hole525 =
      true := by
  decide +kernel

/-- Goal of hole 526 of the hub size 7 presentation. -/
def goal526 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons6 .pr69 .pr55 (.cons .pr79 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr66 .pr69 (.cons .pr67 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr79 .pr55 (.cons .pr77 .pr59 (.cons .pr77 .pr55 (.cons .pr67 .pr56 (.cons
    .pr66 .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 526 of the hub size 7 presentation. -/
def hole526 : Script :=
  (.split .spoke 4 6 false false (.hubcap (.one 1 1 (.one 3 0 (.one 4 1 (.two 0 2 3 (.two 5 6 5
    .nil)))))) (.hubcap (.one 1 1 (.one 3 1 (.two 0 2 3 (.two 4 5 2 (.two 4 6 4 (.two 5 6 5
    .nil))))))))

theorem hole526_ok :
    checkScript theRedpart theDruleFork [] c2holes goal526.1 goal526.2.1 goal526.2.2 hole526 =
      true := by
  decide +kernel

/-- Goal of hole 527 of the hub size 7 presentation. -/
def goal527 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons6 .pr69 .pr55 (.cons .pr79 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr79 .pr55 (.cons .pr77 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr56 (.cons
    .pr77 .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 527 of the hub size 7 presentation. -/
def hole527 : Script :=
  (.split .spoke 3 6 false false (.hubcap (.one 1 1 (.one 4 0 (.two 3 5 4 (.two 0 2 3 (.two 0 6 5
    (.two 2 6 3 .nil))))))) (.split .hat 2 5 true false .reducible (.split .fan2 2 5 true false
    .reducible (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 1 (.two 3 4 3
    (.two 5 6 3 .nil)))))) (.hubcap (.one 0 3 (.one 1 1 (.one 2 0 (.one 6 2 (.two 3 4 3 (.two 3 5 3
    (.two 4 5 3 .nil))))))))))))

theorem hole527_ok :
    checkScript theRedpart theDruleFork [] c2holes goal527.1 goal527.2.1 goal527.2.2 hole527 =
      true := by
  decide +kernel

/-- Goal of hole 528 of the hub size 7 presentation. -/
def goal528 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr55 (.cons6 .pr69 .pr55 (.cons .pr69 .pr59
    (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr69 (.cons .pr67 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr79 .pr55 (.cons .pr66 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr67 .pr69 (.cons .pr67 .pr56 .nil))))))))

/-- Hole 528 of the hub size 7 presentation. -/
def hole528 : Script :=
  (.split .spoke 3 6 false false (.split .fan1 3 5 true false .reducible (.split .spoke 5 6 false
    false (.hubcap (.one 4 0 (.two 0 6 5 (.two 1 3 2 (.two 2 5 3 .nil))))) (.split .spoke 6 6 false
    false (.hubcap (.one 0 2 (.two 1 3 2 (.two 2 5 2 (.two 4 6 4 .nil))))) (.hubcap (.one 0 3 (.one
    1 1 (.one 2 0 (.one 3 0 (.one 4 1 (.two 5 6 5 .nil)))))))))) (.split .hat 2 5 true false
    .reducible (.split .fan1 2 5 true false .reducible (.split .fan1 3 5 true false .reducible
    (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 1 (.one 4 1 (.two
    5 6 3 .nil))))))) (.split .hat 2 6 true false .reducible (.split .fan1 6 5 true false
    .reducible (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 1
    (.one 4 1 (.one 5 1 (.one 6 2 .nil)))))))) (.split .spoke 4 6 true false .reducible (.split
    .hat 4 5 true false .reducible (.hubcap (.one 0 3 (.one 1 1 (.one 2 1 (.one 3 1 (.one 4 (-1)
    (.two 5 6 5 .nil)))))))))))))))))

theorem hole528_ok :
    checkScript theRedpart theDruleFork [] c2holes goal528.1 goal528.2.1 goal528.2.2 hole528 =
      true := by
  decide +kernel

/-- Goal of hole 529 of the hub size 7 presentation. -/
def goal529 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr89 .pr59
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr69 .pr69 (.cons .pr89 .pr59 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr67 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 529 of the hub size 7 presentation. -/
def hole529 : Script :=
  (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 (-1) (.two 3 4 3 (.two 5 6 4
    .nil)))))) (.split .fan1 6 5 true false .reducible (.split .spoke 5 6 false false (.hubcap
    (.one 0 3 (.one 1 2 (.one 2 (-1) (.one 6 2 (.two 3 4 3 (.two 3 5 3 (.two 4 5 3 .nil))))))))
    (.hubcap (.one 0 3 (.one 1 2 (.one 2 (-1) (.two 3 4 1 (.two 5 6 5 .nil)))))))))

theorem hole529_ok :
    checkScript theRedpart theDruleFork [] c2holes goal529.1 goal529.2.1 goal529.2.2 hole529 =
      true := by
  decide +kernel

/-- Goal of hole 530 of the hub size 7 presentation. -/
def goal530 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55 (.cons
    .pr59 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr89 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr55
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr69 (.cons .pr59 .pr55
    (.cons .pr59 .pr55 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))), (.cons
    .pr55 .pr55 (.cons6 .pr69 .pr69 (.cons .pr67 .pr55 (.cons .pr67 .pr55 (.cons .pr67 .pr59 (.cons
    .pr67 .pr69 (.cons .pr67 .pr59 .nil))))))))

/-- Hole 530 of the hub size 7 presentation. -/
def hole530 : Script :=
  (.split .spoke 3 6 true false .reducible (.split .fan1 3 5 true false .reducible (.split .spoke 2
    6 true false (.hubcap (.one 0 2 (.one 1 3 (.one 2 1 (.one 3 0 (.one 4 1 (.one 5 1 (.one 6 2
    .nil)))))))) (.split .spoke 6 6 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 1 (.one 3 1
    (.two 4 5 1 (.two 4 6 4 (.two 5 6 4 .nil)))))))) (.split .fan1 2 5 true false .reducible
    (.split .fan1 6 5 true false .reducible (.split .spoke 5 6 false false (.hubcap (.one 0 3 (.one
    1 2 (.one 2 0 (.one 3 1 (.one 4 0 (.one 5 2 (.one 6 2 .nil)))))))) (.split .spoke 4 6 false
    false (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 0 (.one 4 0 (.two 5 6 5 .nil)))))))
    (.split .hat 1 6 false false (.hubcap (.one 0 3 (.one 1 1 (.one 2 0 (.one 3 1 (.one 4 0 (.two 5
    6 5 .nil))))))) (.hubcap (.one 0 3 (.one 1 2 (.one 2 0 (.one 3 1 (.one 4 0 (.two 5 6 4
    .nil))))))))))))))))

theorem hole530_ok :
    checkScript theRedpart theDruleFork [] c2holes goal530.1 goal530.2.1 goal530.2.2 hole530 =
      true := by
  decide +kernel

/-- The goals of the holes of part 15. -/
def part15Holes : List ScriptGoal :=
  [goal499, goal500, goal501, goal502, goal503, goal504, goal505, goal506, goal507, goal508,
    goal509, goal510, goal511, goal512, goal513, goal514, goal515, goal516, goal517, goal518,
    goal519, goal520, goal521, goal522, goal523, goal524, goal525, goal526, goal527, goal528,
    goal529, goal530]

theorem part15Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part15Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole499_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole500_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole501_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole502_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole503_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole504_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole505_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole506_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole507_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole508_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole509_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole510_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole511_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole512_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole513_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole514_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole515_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole516_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole517_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole518_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole519_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole520_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole521_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole522_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole523_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole524_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole525_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole526_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole527_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole528_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole529_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole530_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
