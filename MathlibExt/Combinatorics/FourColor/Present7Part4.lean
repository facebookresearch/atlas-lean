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
# Presentation for hub size 7, part 4

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the presentation script for hub size 7, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Goal of hole 118 of the hub size 7 presentation. -/
def goal118 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr69
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 118 of the hub size 7 presentation. -/
def hole118 : Script :=
  (.split .spoke 5 7 false false (.hubcap (.one 0 2 (.one 1 4 (.one 4 2 (.one 5 0 (.one 6 0 (.two 2
    3 2 .nil))))))) (.split .spoke 6 7 false false (.hubcap (.one 0 2 (.one 1 4 (.one 2 3 (.one 4 2
    (.one 6 (-1) (.two 3 5 0 .nil))))))) (.split .hat 6 5 true false .reducible (.split .hat 2 5
    false false (.hubcap (.one 0 2 (.one 1 3 (.one 2 2 (.one 3 0 (.one 4 2 (.one 5 1 (.one 6 0
    .nil)))))))) (.hubcap (.one 0 2 (.one 1 4 (.one 2 3 (.one 3 (-2) (.one 4 2 (.one 5 1 (.one 6 0
    .nil))))))))))))

theorem hole118_ok :
    checkScript theRedpart theDruleFork [] c2holes goal118.1 goal118.2.1 goal118.2.2 hole118 =
      true := by
  decide +kernel

/-- Goal of hole 119 of the hub size 7 presentation. -/
def goal119 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons6 .pr55 .pr55
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons6 .pr55 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 119 of the hub size 7 presentation. -/
def hole119 : Script :=
  .reducible

theorem hole119_ok :
    checkScript theRedpart theDruleFork [] c2holes goal119.1 goal119.2.1 goal119.2.2 hole119 =
      true := by
  decide +kernel

/-- Goal of hole 120 of the hub size 7 presentation. -/
def goal120 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr69 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons6 .pr55 .pr69 (.cons .pr55 .pr69 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 120 of the hub size 7 presentation. -/
def hole120 : Script :=
  (.split .spoke 3 7 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 3 (-1) (.one 4 2
    (.two 5 6 0 .nil))))))) (.split .hat 3 5 true false .reducible (.split .hat 4 5 true false
    .reducible (.split .spoke 6 7 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 4 2
    (.one 6 (-1) (.two 3 5 0 .nil))))))) (.split .hat 4 6 false false (.hubcap (.one 0 3 (.one 1 4
    (.one 2 2 (.one 3 (-1) (.one 4 2 (.two 5 6 0 .nil))))))) (.split .hat 5 5 true false .reducible
    (.split .hat 0 5 false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 2 (.one 3 0 (.one 4 2 (.one 5
    0 (.one 6 (-1) .nil)))))))) (.hubcap (.one 0 3 (.one 1 4 (.one 2 2 (.one 3 0 (.one 4 2 (.one 5
    (-1) (.one 6 (-1) .nil)))))))))))))))

theorem hole120_ok :
    checkScript theRedpart theDruleFork [] c2holes goal120.1 goal120.2.1 goal120.2.2 hole120 =
      true := by
  decide +kernel

/-- Goal of hole 121 of the hub size 7 presentation. -/
def goal121 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons6 .pr55 .pr66
    (.cons .pr55 .pr55 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons6 .pr55 .pr66 (.cons .pr55 .pr55 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 121 of the hub size 7 presentation. -/
def hole121 : Script :=
  .reducible

theorem hole121_ok :
    checkScript theRedpart theDruleFork [] c2holes goal121.1 goal121.2.1 goal121.2.2 hole121 =
      true := by
  decide +kernel

/-- Goal of hole 122 of the hub size 7 presentation. -/
def goal122 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons6 .pr55 .pr79 (.cons .pr55 .pr55 (.cons .pr99 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 122 of the hub size 7 presentation. -/
def hole122 : Script :=
  (.split .spoke 5 7 false false (.split .spoke 6 7 false false (.hubcap (.one 0 3 (.one 1 5 (.one
    2 3 (.one 3 (-2) (.one 4 2 (.one 5 0 (.one 6 (-1) .nil)))))))) (.split .hat 3 5 true false
    (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-2) (.one 4 2 (.one 5 0 (.one 6 (-1)
    .nil)))))))) (.split .hat 0 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 (-2)
    (.one 4 2 (.one 5 0 (.one 6 (-1) .nil)))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3
    (-2) (.one 4 2 (.one 5 (-1) (.one 6 (-1) .nil))))))))))) (.split .hat 5 5 true false (.hubcap
    (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-2) (.one 4 2 (.one 5 1 (.one 6 (-2) .nil))))))))
    (.split .spoke 6 7 false false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-2) (.one 4 2
    (.one 5 0 (.one 6 (-1) .nil)))))))) (.split .hat 6 5 true false .reducible (.split .hat 3 5
    true false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-2) (.one 4 2 (.one 5 0 (.one 6 (-1)
    .nil)))))))) (.split .hat 0 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 (-2)
    (.one 4 2 (.one 5 0 (.one 6 (-1) .nil)))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3
    (-2) (.one 4 2 (.one 5 (-1) (.one 6 (-1) .nil))))))))))))))

theorem hole122_ok :
    checkScript theRedpart theDruleFork [] c2holes goal122.1 goal122.2.1 goal122.2.2 hole122 =
      true := by
  decide +kernel

/-- Goal of hole 123 of the hub size 7 presentation. -/
def goal123 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons6 .pr55 .pr79 (.cons .pr55 .pr55 (.cons .pr88 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 123 of the hub size 7 presentation. -/
def hole123 : Script :=
  (.split .spoke 5 7 false false (.split .spoke 6 7 false false (.hubcap (.one 0 3 (.one 1 5 (.one
    2 3 (.one 3 (-2) (.one 4 2 (.one 5 0 (.one 6 (-1) .nil)))))))) (.split .hat 3 5 true false
    (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-2) (.one 4 2 (.one 5 0 (.one 6 (-1)
    .nil)))))))) (.split .hat 0 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 (-2)
    (.one 4 2 (.one 5 0 (.one 6 (-1) .nil)))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3
    (-2) (.one 4 2 (.one 5 (-1) (.one 6 (-1) .nil))))))))))) (.split .hat 5 5 true false (.hubcap
    (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-2) (.one 4 2 (.one 5 1 (.one 6 (-2) .nil))))))))
    (.split .spoke 6 7 false false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-2) (.one 4 2
    (.one 5 0 (.one 6 (-1) .nil)))))))) (.split .hat 6 5 true false .reducible (.split .hat 3 5
    true false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-2) (.one 4 2 (.one 5 0 (.one 6 (-1)
    .nil)))))))) (.split .hat 0 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 (-2)
    (.one 4 2 (.one 5 0 (.one 6 (-1) .nil)))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3
    (-2) (.one 4 2 (.one 5 (-1) (.one 6 (-1) .nil))))))))))))))

theorem hole123_ok :
    checkScript theRedpart theDruleFork [] c2holes goal123.1 goal123.2.1 goal123.2.2 hole123 =
      true := by
  decide +kernel

/-- Goal of hole 124 of the hub size 7 presentation. -/
def goal124 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons6 .pr55 .pr79 (.cons .pr55 .pr55 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 124 of the hub size 7 presentation. -/
def hole124 : Script :=
  (.split .hat 3 6 true false .reducible (.split .hat 4 5 true false .reducible (.split .hat 0 5
    false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 (-2) (.one 4 2 (.one 5 1 (.one 6
    (-1) .nil)))))))) (.split .spoke 6 7 true false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3
    (-2) (.one 4 2 (.one 5 (-1) (.one 6 (-1) .nil)))))))) (.split .spoke 5 7 false false (.hubcap
    (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-2) (.one 4 2 (.one 5 0 (.one 6 (-1) .nil))))))))
    (.split .hat 4 6 true false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 (-2) (.one 4 2 (.one
    5 0 (.one 6 (-1) .nil)))))))) (.split .hat 5 5 false false (.hubcap (.one 0 3 (.one 1 5 (.one 2
    3 (.one 3 (-2) (.one 4 2 (.one 5 0 (.one 6 (-1) .nil)))))))) (.hubcap (.one 0 3 (.one 1 5 (.one
    2 3 (.one 3 (-2) (.one 4 2 (.one 5 1 (.one 6 (-2) .nil)))))))))))))))

theorem hole124_ok :
    checkScript theRedpart theDruleFork [] c2holes goal124.1 goal124.2.1 goal124.2.2 hole124 =
      true := by
  decide +kernel

/-- Goal of hole 125 of the hub size 7 presentation. -/
def goal125 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 125 of the hub size 7 presentation. -/
def hole125 : Script :=
  (.similar 0 2 true)

theorem hole125_ok :
    checkScript theRedpart theDruleFork [] c2holes goal125.1 goal125.2.1 goal125.2.2 hole125 =
      true := by
  decide +kernel

/-- Goal of hole 126 of the hub size 7 presentation. -/
def goal126 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 126 of the hub size 7 presentation. -/
def hole126 : Script :=
  (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 0 (.one 4 2 (.two 5 6 2 .nil)))))))

theorem hole126_ok :
    checkScript theRedpart theDruleFork [] c2holes goal126.1 goal126.2.1 goal126.2.2 hole126 =
      true := by
  decide +kernel

/-- Goal of hole 127 of the hub size 7 presentation. -/
def goal127 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 127 of the hub size 7 presentation. -/
def hole127 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 2 (.one 4 2 (.two 5 6 2 .nil)))))))

theorem hole127_ok :
    checkScript theRedpart theDruleFork [] c2holes goal127.1 goal127.2.1 goal127.2.2 hole127 =
      true := by
  decide +kernel

/-- Goal of hole 128 of the hub size 7 presentation. -/
def goal128 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr79 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr79 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 128 of the hub size 7 presentation. -/
def hole128 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.two 1 3 2 (.two 5 6 2 .nil))))))

theorem hole128_ok :
    checkScript theRedpart theDruleFork [] c2holes goal128.1 goal128.2.1 goal128.2.2 hole128 =
      true := by
  decide +kernel

/-- Goal of hole 129 of the hub size 7 presentation. -/
def goal129 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr79 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr56 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr79 (.cons .pr79 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 129 of the hub size 7 presentation. -/
def hole129 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.two 1 3 2 (.two 5 6 2 .nil))))))

theorem hole129_ok :
    checkScript theRedpart theDruleFork [] c2holes goal129.1 goal129.2.1 goal129.2.2 hole129 =
      true := by
  decide +kernel

/-- Goal of hole 130 of the hub size 7 presentation. -/
def goal130 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr56 (.cons .pr55 .pr59 (.cons .pr88 .pr59 (.cons .pr55 .pr56 (.cons .pr89 .pr59 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 130 of the hub size 7 presentation. -/
def hole130 : Script :=
  (.split .spoke 6 7 false false (.hubcap (.one 0 2 (.one 1 2 (.one 2 2 (.one 3 2 (.one 4 2 (.one 5
    0 (.one 6 0 .nil)))))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 2 2 (.one 3 2
    (.one 4 2 (.one 5 0 (.two 1 6 2 .nil))))))) (.split .hat 2 5 true false (.hubcap (.one 0 2
    (.one 1 2 (.one 2 2 (.one 3 1 (.one 4 2 (.one 5 0 (.one 6 1 .nil)))))))) (.split .hat 3 5 false
    false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 1 (.one 4 2 (.one 5 0 (.one 6 2
    .nil)))))))) (.split .hat 4 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 1
    (.one 4 2 (.one 5 0 (.one 6 2 .nil)))))))) (.split .hat 5 5 false false (.hubcap (.one 0 2
    (.one 1 1 (.one 2 2 (.one 3 1 (.one 4 2 (.one 5 0 (.one 6 2 .nil)))))))) (.split .hat 0 5 false
    false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 2 (.one 4 2 (.one 5 0 (.one 6 1
    .nil)))))))) (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 2 (.one 4 2 (.one 5 (-1) (.one 6 2
    .nil)))))))))))))))

theorem hole130_ok :
    checkScript theRedpart theDruleFork [] c2holes goal130.1 goal130.2.1 goal130.2.2 hole130 =
      true := by
  decide +kernel

/-- Goal of hole 131 of the hub size 7 presentation. -/
def goal131 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr88 .pr56 (.cons .pr55 .pr59 (.cons .pr88 .pr59
    (.cons .pr55 .pr56 (.cons .pr77 .pr59 (.cons .pr89 .pr59 .nil))))))))

/-- Hole 131 of the hub size 7 presentation. -/
def hole131 : Script :=
  (.similar 0 2 true)

theorem hole131_ok :
    checkScript theRedpart theDruleFork [] c2holes goal131.1 goal131.2.1 goal131.2.2 hole131 =
      true := by
  decide +kernel

/-- Goal of hole 132 of the hub size 7 presentation. -/
def goal132 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr55 .pr79 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr88 .pr56 (.cons .pr55 .pr79 (.cons .pr88 .pr59
    (.cons .pr55 .pr56 (.cons .pr77 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 132 of the hub size 7 presentation. -/
def hole132 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.two 1 3 2 (.two 5 6 2 .nil))))))

theorem hole132_ok :
    checkScript theRedpart theDruleFork [] c2holes goal132.1 goal132.2.1 goal132.2.2 hole132 =
      true := by
  decide +kernel

/-- Goal of hole 133 of the hub size 7 presentation. -/
def goal133 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr79 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr88 .pr56 (.cons .pr55 .pr56 (.cons .pr88 .pr79
    (.cons .pr55 .pr56 (.cons .pr77 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 133 of the hub size 7 presentation. -/
def hole133 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.two 1 3 2 (.two 5 6 2 .nil))))))

theorem hole133_ok :
    checkScript theRedpart theDruleFork [] c2holes goal133.1 goal133.2.1 goal133.2.2 hole133 =
      true := by
  decide +kernel

/-- Goal of hole 134 of the hub size 7 presentation. -/
def goal134 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr55 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr88 .pr56 (.cons .pr55 .pr56 (.cons .pr88 .pr56
    (.cons .pr55 .pr56 (.cons .pr77 .pr55 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 134 of the hub size 7 presentation. -/
def hole134 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.two 1 3 3 (.two 5 6 1 .nil))))))

theorem hole134_ok :
    checkScript theRedpart theDruleFork [] c2holes goal134.1 goal134.2.1 goal134.2.2 hole134 =
      true := by
  decide +kernel

/-- Goal of hole 135 of the hub size 7 presentation. -/
def goal135 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59
    (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89
    .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr88 .pr56 (.cons .pr55 .pr56 (.cons .pr88 .pr56
    (.cons .pr55 .pr56 (.cons .pr77 .pr69 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 135 of the hub size 7 presentation. -/
def hole135 : Script :=
  (.split .hat 2 5 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 1 (.one 4 2 (.two 5 6
    2 .nil))))))) (.split .hat 4 5 false false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 1
    (.one 6 1 (.two 1 3 2 .nil))))))) (.split .hat 5 6 true false (.hubcap (.one 0 2 (.one 2 2
    (.one 4 2 (.one 5 1 (.one 6 1 (.two 1 3 2 .nil))))))) (.split .hat 6 5 false false (.hubcap
    (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 1 (.two 1 3 3 .nil))))))) (.split .hat 0 5
    false false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 1 (.one 6 1 (.two 1 3 2 .nil)))))))
    (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 1 (.two 1 3 3 .nil))))))))))))

theorem hole135_ok :
    checkScript theRedpart theDruleFork [] c2holes goal135.1 goal135.2.1 goal135.2.2 hole135 =
      true := by
  decide +kernel

/-- Goal of hole 136 of the hub size 7 presentation. -/
def goal136 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons7 .pr59 .pr55
    .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons7 .pr59 .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79
    .pr59 (.cons .pr89 .pr59 .nil))))))))

/-- Hole 136 of the hub size 7 presentation. -/
def hole136 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 6 0 (.two 3 5 4 .nil)))))))

theorem hole136_ok :
    checkScript theRedpart theDruleFork [] c2holes goal136.1 goal136.2.1 goal136.2.2 hole136 =
      true := by
  decide +kernel

/-- Goal of hole 137 of the hub size 7 presentation. -/
def goal137 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons7 .pr79 .pr55
    .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons7 .pr79 .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79
    .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 137 of the hub size 7 presentation. -/
def hole137 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 2 (.one 4 2 (.two 5 6 2 .nil)))))))

theorem hole137_ok :
    checkScript theRedpart theDruleFork [] c2holes goal137.1 goal137.2.1 goal137.2.2 hole137 =
      true := by
  decide +kernel

/-- Goal of hole 138 of the hub size 7 presentation. -/
def goal138 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons7 .pr59 .pr55
    .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons7 .pr56 .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79
    .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 138 of the hub size 7 presentation. -/
def hole138 : Script :=
  (.split .fan2 3 5 true false .reducible (.split .hat 0 5 true false (.hubcap (.one 0 2 (.one 1 0
    (.one 2 2 (.one 4 2 (.two 3 5 3 (.two 3 6 5 (.two 5 6 1 .nil)))))))) (.split .spoke 5 7 false
    false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 5 0 (.two 3 6 4 .nil)))))))
    (.split .hat 3 5 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 6 1 (.two 3
    5 3 .nil))))))) (.split .hat 4 6 true false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2
    (.one 5 0 (.two 3 6 4 .nil))))))) (.split .hat 5 5 false false (.hubcap (.one 0 2 (.one 1 0
    (.one 2 2 (.one 3 3 (.one 4 2 (.one 5 0 (.one 6 1 .nil)))))))) (.hubcap (.one 0 2 (.one 1 0
    (.one 2 2 (.one 3 3 (.one 4 2 (.one 5 1 (.one 6 0 .nil))))))))))))))

theorem hole138_ok :
    checkScript theRedpart theDruleFork [] c2holes goal138.1 goal138.2.1 goal138.2.2 hole138 =
      true := by
  decide +kernel

/-- Goal of hole 139 of the hub size 7 presentation. -/
def goal139 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr79 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr99 .pr59 (.cons .pr55 .pr59 (.cons7 .pr59 .pr69 .pr59 (.cons .pr55 .pr79 (.cons .pr79 .pr59
    (.cons .pr79 .pr59 .nil))))))))

/-- Hole 139 of the hub size 7 presentation. -/
def hole139 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 2 (.one 4 2 (.two 5 6 2 .nil)))))))

theorem hole139_ok :
    checkScript theRedpart theDruleFork [] c2holes goal139.1 goal139.2.1 goal139.2.2 hole139 =
      true := by
  decide +kernel

/-- Goal of hole 140 of the hub size 7 presentation. -/
def goal140 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr99 .pr59 (.cons .pr55 .pr59 (.cons7 .pr59 .pr69 .pr59 (.cons .pr55 .pr56 (.cons .pr89 .pr59
    (.cons .pr79 .pr59 .nil))))))))

/-- Hole 140 of the hub size 7 presentation. -/
def hole140 : Script :=
  (.split .spoke 6 7 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 4 (.one 4 2 (.one 5
    0 (.one 6 0 .nil)))))))) (.split .hat 4 5 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2
    (.one 4 2 (.one 5 0 (.two 3 6 4 .nil))))))) (.split .hat 0 5 false false (.hubcap (.one 0 2
    (.one 1 0 (.one 2 2 (.one 3 4 (.one 4 2 (.one 5 0 (.one 6 0 .nil)))))))) (.hubcap (.one 0 2
    (.one 1 0 (.one 2 2 (.one 4 2 (.one 5 (-1) (.two 3 6 5 .nil))))))))))

theorem hole140_ok :
    checkScript theRedpart theDruleFork [] c2holes goal140.1 goal140.2.1 goal140.2.2 hole140 =
      true := by
  decide +kernel

/-- Goal of hole 141 of the hub size 7 presentation. -/
def goal141 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr99 .pr59 (.cons .pr55 .pr59 (.cons7 .pr59 .pr69 .pr59 (.cons .pr55 .pr56 (.cons .pr77 .pr59
    (.cons .pr79 .pr59 .nil))))))))

/-- Hole 141 of the hub size 7 presentation. -/
def hole141 : Script :=
  (.split .hat 5 5 true false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 5 1 (.two 3 6
    3 .nil))))))) (.split .spoke 6 7 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2
    (.one 6 0 (.two 3 5 4 .nil))))))) (.split .hat 4 5 false false (.hubcap (.one 0 2 (.one 1 0
    (.one 2 2 (.one 4 2 (.two 3 5 3 (.two 3 6 4 (.two 5 6 2 .nil)))))))) (.split .hat 6 5 true
    false .reducible (.split .hat 5 6 true false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 4
    (.one 4 2 (.one 5 0 (.one 6 0 .nil)))))))) (.split .hat 0 5 false false (.hubcap (.one 0 2
    (.one 1 0 (.one 2 2 (.one 3 4 (.one 4 2 (.one 5 0 (.one 6 0 .nil)))))))) (.hubcap (.one 0 2
    (.one 1 0 (.one 2 2 (.one 4 2 (.one 5 (-1) (.two 3 6 5 .nil)))))))))))))

theorem hole141_ok :
    checkScript theRedpart theDruleFork [] c2holes goal141.1 goal141.2.1 goal141.2.2 hole141 =
      true := by
  decide +kernel

/-- Goal of hole 142 of the hub size 7 presentation. -/
def goal142 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr89 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr89 .pr59 .nil))))))))

/-- Hole 142 of the hub size 7 presentation. -/
def hole142 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 0 (.two 1 3 4 .nil)))))))

theorem hole142_ok :
    checkScript theRedpart theDruleFork [] c2holes goal142.1 goal142.2.1 goal142.2.2 hole142 =
      true := by
  decide +kernel

/-- Goal of hole 143 of the hub size 7 presentation. -/
def goal143 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr79 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr79 (.cons
    .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 143 of the hub size 7 presentation. -/
def hole143 : Script :=
  (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 0 (.two 1 3 4 .nil)))))))

theorem hole143_ok :
    checkScript theRedpart theDruleFork [] c2holes goal143.1 goal143.2.1 goal143.2.2 hole143 =
      true := by
  decide +kernel

/-- Goal of hole 144 of the hub size 7 presentation. -/
def goal144 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr56 (.cons
    .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons
    .pr77 .pr59 .nil))))))))

/-- Hole 144 of the hub size 7 presentation. -/
def hole144 : Script :=
  (.split .hat 4 5 false false (.split .hat 1 6 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2
    (.one 4 2 (.one 5 0 (.two 3 6 4 .nil))))))) (.split .hat 0 5 false false (.hubcap (.one 0 2
    (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 1 (.two 1 3 3 .nil))))))) (.hubcap (.one 0 2 (.one 2 2
    (.one 4 2 (.one 5 (-1) (.two 1 3 4 (.two 1 6 3 (.two 3 6 4 .nil)))))))))) (.split .hat 0 5
    false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 4 (.one 4 2 (.one 5 0 (.one 6 0
    .nil)))))))) (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 5 (-1) (.two 3 6 5
    .nil)))))))))

theorem hole144_ok :
    checkScript theRedpart theDruleFork [] c2holes goal144.1 goal144.2.1 goal144.2.2 hole144 =
      true := by
  decide +kernel

/-- Goal of hole 145 of the hub size 7 presentation. -/
def goal145 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr79 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr55 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr79 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 145 of the hub size 7 presentation. -/
def hole145 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.two 3 5 5 (.two 3 6 3 (.two 5 6 1 .nil))))))))

theorem hole145_ok :
    checkScript theRedpart theDruleFork [] c2holes goal145.1 goal145.2.1 goal145.2.2 hole145 =
      true := by
  decide +kernel

/-- Goal of hole 146 of the hub size 7 presentation. -/
def goal146 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr55 (.cons .pr79 .pr55 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr55 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 146 of the hub size 7 presentation. -/
def hole146 : Script :=
  (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 4 (.one 4 2 (.one 5 1 (.one 6 (-1) .nil))))))))

theorem hole146_ok :
    checkScript theRedpart theDruleFork [] c2holes goal146.1 goal146.2.1 goal146.2.2 hole146 =
      true := by
  decide +kernel

/-- Goal of hole 147 of the hub size 7 presentation. -/
def goal147 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr55 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr69 (.cons .pr77 .pr55 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 147 of the hub size 7 presentation. -/
def hole147 : Script :=
  (.split .hat 2 5 false false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.two 1 6 0 (.two 3 5 4
    .nil)))))) (.split .hat 1 5 true false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.two 1 6 1 (.two
    3 5 3 .nil)))))) (.split .spoke 6 7 false false (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 4
    2 (.one 6 (-1) (.two 3 5 4 .nil))))))) (.split .hat 3 5 false false (.hubcap (.one 0 2 (.one 1
    1 (.one 2 2 (.one 3 2 (.one 4 2 (.two 5 6 1 .nil))))))) (.split .fan1 5 5 true false .reducible
    (.split .fan3 1 5 true false .reducible (.split .hat 4 6 true false (.hubcap (.one 0 2 (.one 1
    1 (.one 2 2 (.one 3 2 (.one 4 2 (.one 5 1 (.one 6 0 .nil)))))))) (.split .hat 0 5 false false
    (.hubcap (.one 0 2 (.one 1 0 (.one 2 2 (.one 3 3 (.one 4 2 (.one 5 1 (.one 6 0 .nil))))))))
    (.hubcap (.one 0 2 (.one 1 1 (.one 2 2 (.one 3 3 (.one 4 2 (.one 5 0 (.one 6 0
    .nil))))))))))))))))

theorem hole147_ok :
    checkScript theRedpart theDruleFork [] c2holes goal147.1 goal147.2.1 goal147.2.2 hole147 =
      true := by
  decide +kernel

/-- Goal of hole 148 of the hub size 7 presentation. -/
def goal148 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr69
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 148 of the hub size 7 presentation. -/
def hole148 : Script :=
  (.split .spoke 6 7 false false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 1 (.one 6 0 (.two 1
    3 3 .nil))))))) (.split .hat 0 5 true false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.two 1 3 3
    (.two 5 6 1 .nil)))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 1 0 (.one 2 2
    (.one 4 2 (.one 6 1 (.two 3 5 3 .nil))))))) (.split .hat 2 5 false false (.hubcap (.one 0 2
    (.one 1 0 (.one 2 2 (.one 4 2 (.one 6 1 (.two 3 5 3 .nil))))))) (.hubcap (.one 0 2 (.one 1 1
    (.one 2 2 (.one 3 1 (.one 4 2 (.one 5 1 (.one 6 1 .nil))))))))))))

theorem hole148_ok :
    checkScript theRedpart theDruleFork [] c2holes goal148.1 goal148.2.1 goal148.2.2 hole148 =
      true := by
  decide +kernel

/-- Goal of hole 149 of the hub size 7 presentation. -/
def goal149 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    .nil)))))))], (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons
    .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr77 .pr69 (.cons
    .pr79 .pr59 .nil))))))))

/-- Hole 149 of the hub size 7 presentation. -/
def hole149 : Script :=
  (.split .spoke 6 7 false false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 0 (.two 1
    3 4 .nil))))))) (.split .hat 0 5 true false (.hubcap (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 (-1)
    (.one 6 1 (.two 1 3 4 .nil))))))) (.split .hat 1 5 false false (.hubcap (.one 0 2 (.one 1 0
    (.one 2 2 (.one 4 2 (.one 5 0 (.two 3 6 4 .nil))))))) (.split .hat 2 5 false false (.hubcap
    (.one 0 2 (.one 1 0 (.one 2 2 (.one 4 2 (.one 5 0 (.two 3 6 4 .nil))))))) (.hubcap (.one 0 2
    (.one 1 1 (.one 2 2 (.one 3 2 (.one 4 2 (.one 5 0 (.one 6 1 .nil))))))))))))

theorem hole149_ok :
    checkScript theRedpart theDruleFork [] c2holes goal149.1 goal149.2.1 goal149.2.2 hole149 =
      true := by
  decide +kernel

/-- Goal of hole 150 of the hub size 7 presentation. -/
def goal150 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))))

/-- Hole 150 of the hub size 7 presentation. -/
def hole150 : Script :=
  (.similar 0 2 true)

theorem hole150_ok :
    checkScript theRedpart theDruleFork [] c2holes goal150.1 goal150.2.1 goal150.2.2 hole150 =
      true := by
  decide +kernel

/-- Goal of hole 151 of the hub size 7 presentation. -/
def goal151 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr59 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr89
    .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr89 .pr59 .nil))))))))

/-- Hole 151 of the hub size 7 presentation. -/
def hole151 : Script :=
  (.hubcapCut (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 0 (.two 1 3 4 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, .leaf, (.node .leaf (.node (.hole 0) (.node (.hole 1) (.hole 2))))])

theorem hole151_ok :
    checkScript theRedpart theDruleFork [] c2holes goal151.1 goal151.2.1 goal151.2.2 hole151 =
      true := by
  decide +kernel

/-- Goal of hole 152 of the hub size 7 presentation. -/
def goal152 : ScriptGoal :=
  ([(.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr79 .pr59 (.cons .pr79 .pr59 .nil))))))), (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons
    .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr79 .pr59
    .nil))))))), (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons
    .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil)))))))], (.cons .pr55 .pr79 (.cons .pr59
    .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr79
    .pr59 .nil))))))), (.cons .pr55 .pr79 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr77 .pr59 .nil))))))))

/-- Hole 152 of the hub size 7 presentation. -/
def hole152 : Script :=
  (.hubcapCut (.one 0 2 (.one 2 2 (.one 4 2 (.one 5 0 (.one 6 0 (.two 1 3 4 .nil)))))) [.leaf,
    .leaf, .leaf, .leaf, .leaf, .leaf])

theorem hole152_ok :
    checkScript theRedpart theDruleFork [] c2holes goal152.1 goal152.2.1 goal152.2.2 hole152 =
      true := by
  decide +kernel

/-- The goals of the holes of part 4. -/
def part4Holes : List ScriptGoal :=
  [goal118, goal119, goal120, goal121, goal122, goal123, goal124, goal125, goal126, goal127,
    goal128, goal129, goal130, goal131, goal132, goal133, goal134, goal135, goal136, goal137,
    goal138, goal139, goal140, goal141, goal142, goal143, goal144, goal145, goal146, goal147,
    goal148, goal149, goal150, goal151, goal152]

theorem part4Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part4Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole118_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole119_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole120_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole121_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole122_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole123_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole124_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole125_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole126_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole127_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole128_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole129_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole130_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole131_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole132_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole133_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole134_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole135_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole136_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole137_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole138_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole139_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole140_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole141_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole142_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole143_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole144_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole145_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole146_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole147_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole148_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole149_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole150_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole151_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole152_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
