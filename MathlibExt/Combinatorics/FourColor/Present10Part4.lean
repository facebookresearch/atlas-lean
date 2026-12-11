/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present10.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present10Cuts

/-!
# Presentation for hub size 10, part 4

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present10.v`): subtrees of the presentation script for hub size 10, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present10

/-- Goal of hole 126 of the hub size 10 presentation. -/
def goal126 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr69 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr69 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 (.cons .pr55 .pr59 (.cons .pr56 .pr59
    (.cons .pr55 .pr59 (.cons .pr57 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 .nil)))))))))))

/-- Hole 126 of the hub size 10 presentation. -/
def hole126 : Script :=
  (.split .hat 1 6 false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 5
    (.one 6 4 (.one 7 5 (.one 8 4 (.one 9 5 .nil))))))))))) (.split .fan1 1 5 true false .reducible
    (.split .hat 2 5 false false (.hubcap (.one 1 4 (.one 2 2 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6
    4 (.one 7 5 (.one 9 5 (.two 0 8 7 .nil)))))))))) (.split .fan1 1 6 true false .reducible
    (.split .hat 4 5 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 3 (.one 9 5 (.two 3 6 7 (.two
    4 7 8 (.two 5 8 8 .nil)))))))) (.split .fan1 3 5 true false .reducible (.split .spoke 7 5 false
    true (.split .spoke 5 5 false false (.hubcap (.one 0 4 (.one 2 3 (.one 3 4 (.one 9 5 (.two 1 8
    8 (.two 4 6 7 (.two 5 7 9 .nil)))))))) (.split .spoke 7 6 true false .reducible (.split .hat 5
    6 true false .reducible (.split .hat 0 5 false false (.similar 0 7 true) (.split .spoke 9 6
    false false (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4
    (.one 7 4 (.one 8 2 (.one 9 4 .nil))))))))))) (.split .fan1 9 5 true false .reducible (.split
    .hat 1 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 5 (.one
    6 4 (.one 7 4 (.one 8 3 (.one 9 5 .nil))))))))))) (.hubcap (.one 0 4 (.one 1 5 (.one 2 3 (.one
    3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 9 5 (.two 7 8 6 .nil))))))))))))))))) (.split .spoke 5
    5 true false .reducible (.split .spoke 9 6 true false .reducible (.split .hat 5 5 false false
    (.similar 0 2 false) (.split .hat 0 5 false false (.similar 0 7 true) (.split .hat 3 6 true
    false .reducible (.split .fan1 5 5 true false .reducible (.split .hat 1 5 false false (.hubcap
    (.one 0 2 (.one 1 4 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.one
    9 4 .nil))))))))))) (.hubcap (.one 0 3 (.one 1 5 (.one 2 3 (.one 3 4 (.one 4 4 (.one 5 5 (.one
    6 4 (.one 7 5 (.two 8 9 7 .nil))))))))))))))))))))))))

theorem hole126_ok :
    checkScript theRedpart theDruleFork [] c2holes goal126.1 goal126.2.1 goal126.2.2 hole126 =
      true := by
  decide +kernel

/-- Goal of hole 127 of the hub size 10 presentation. -/
def goal127 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr69 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr57 .pr59
    (.cons .pr55 .pr59 (.cons .pr57 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 .nil)))))))))))

/-- Part of a presentation script. -/
def hole127_0 : Script :=
  (.split .fan1 3 5 true false .reducible (.split .fan1 5 5 true false .reducible (.split .fan1 7 5
    true false .reducible (.split .fan1 9 5 true false .reducible (.split .fan2 1 5 true false
    .reducible (.split .fan2 3 5 true false .reducible (.split .fan2 5 5 true false .reducible
    (.split .fan2 7 5 true false .reducible (.split .fan2 9 5 true false .reducible (.hubcap (.one
    0 2 (.one 1 4 (.one 2 2 (.one 3 4 (.one 4 2 (.one 5 4 (.one 6 2 (.one 7 4 (.one 8 2 (.one 9 4
    .nil))))))))))))))))))))

/-- Hole 127 of the hub size 10 presentation. -/
def hole127 : Script :=
  (.split .hat 0 5 false false (.similar 0 7 true) (.split .spoke 5 5 true true (.split .spoke 1 6
    false false (.hubcap (.one 0 3 (.one 1 4 (.one 4 4 (.one 5 5 (.two 2 7 7 (.two 3 8 8 (.two 6 9
    9 .nil)))))))) (.split .spoke 7 5 true false (.hubcap (.one 1 4 (.one 3 4 (.one 4 4 (.one 5 5
    (.one 6 5 (.one 7 5 (.one 8 4 (.one 9 4 (.two 0 2 5 .nil)))))))))) (.split .hat 1 5 false false
    (.similar 0 8 false) (.split .hat 8 5 false false (.similar 0 9 true) (.split .hat 2 6 true
    false .reducible (.split .fan1 1 5 true false .reducible (.hubcap (.one 0 4 (.one 1 4 (.one 2 3
    (.one 4 4 (.one 5 5 (.one 7 5 (.one 8 3 (.one 9 4 (.two 3 6 8 .nil)))))))))))))))) (.split
    .spoke 7 5 true false (.similar 0 2 false) (.split .hat 1 5 false false (.similar 1 8 false)
    (.split .hat 2 5 false false (.similar 1 5 true) (.split .hat 4 5 false false (.similar 1 3
    true) (.split .hat 5 5 false false (.similar 1 2 false) (.split .hat 6 5 false false (.similar
    1 1 true) (.split .hat 7 5 false false (.similar 1 4 false) (.split .hat 8 5 false false
    (.similar 1 9 true) (.split .hat 9 5 false false (.similar 1 6 false) (.split .spoke 1 6 true
    false .reducible (.split .spoke 3 6 true false .reducible (.split .spoke 5 6 true false
    .reducible (.split .spoke 7 6 true false .reducible (.split .spoke 9 6 true false .reducible
    (.split .fan1 1 5 true false .reducible hole127_0)))))))))))))))))

theorem hole127_ok :
    checkScript theRedpart theDruleFork [] c2holes goal127.1 goal127.2.1 goal127.2.2 hole127 =
      true := by
  decide +kernel

/-- Goal of hole 128 of the hub size 10 presentation. -/
def goal128 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 128 of the hub size 10 presentation. -/
def hole128 : Script :=
  (.split .spoke 7 5 false false (.similar 0 6 false) (.split .spoke 3 7 false false (.hubcapCut
    (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 2 (.one 4 3 (.one 6 4 (.one 7 5 (.one 8 4 (.two 5 9 9
    .nil))))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 190)
    (.node (.hole 191) (.node (.hole 192) (.node (.hole 193) (.node (.hole 194) (.node (.hole 195)
    (.node (.hole 196) (.node (.hole 197) (.node (.hole 198) (.node (.hole 199) (.node (.hole 200)
    (.node (.hole 201) (.node (.hole 202) (.node (.hole 203) (.node (.hole 204) (.node (.hole 205)
    (.node (.hole 206) (.node (.hole 207) (.node (.hole 208) (.node (.hole 209) (.node (.hole 210)
    (.node (.hole 211) (.hole 212)))))))))))))))))))))))]) (.split .spoke 5 7 false false (.hubcap
    (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 3 (.one 7 5 (.one 8 4 (.one 9 5 (.two 5 6 5
    .nil)))))))))) (.split .spoke 9 7 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5
    (.one 4 3 (.one 5 5 (.one 6 4 (.one 7 5 (.one 8 4 (.one 9 1 .nil))))))))))) (.split .hat 2 5
    true false (.hubcapCut (.one 1 5 (.one 2 4 (.one 7 5 (.one 8 4 (.two 0 4 6 (.two 3 5 8 (.two 6
    9 8 .nil))))))) [.leaf, .leaf, .leaf, .leaf, .leaf, (.node (.hole 213) (.node (.hole 214)
    (.node (.hole 215) (.node (.hole 216) (.node (.hole 217) (.node (.hole 218) (.node (.hole 219)
    (.hole 220)))))))), .leaf]) (.split .spoke 9 6 true false (.hubcap (.one 0 4 (.one 1 5 (.one 2
    3 (.one 3 4 (.one 4 2 (.one 5 4 (.one 6 4 (.one 7 5 (.one 8 4 (.one 9 5 .nil))))))))))) (.split
    .spoke 5 6 false true (.split .spoke 3 6 false false (.hubcap (.one 0 4 (.one 1 5 (.one 2 3
    (.one 3 4 (.one 4 2 (.one 5 4 (.one 6 4 (.one 7 5 (.one 8 4 (.one 9 4 .nil))))))))))) (.split
    .hat 1 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one 2 4 (.one 3 5 (.one 4 3 (.one 5 4 (.one
    6 4 (.one 7 5 (.one 8 4 (.one 9 4 .nil))))))))))) (.split .hat 2 6 true false .reducible
    (.split .hat 0 5 true false .reducible (.split .hat 3 5 false false (.hubcap (.one 0 4 (.one 1
    5 (.one 2 3 (.one 3 4 (.one 4 3 (.one 5 4 (.one 6 4 (.one 7 5 (.one 8 4 (.one 9 4
    .nil))))))))))) (.split .fan1 3 5 true false .reducible (.split .hat 4 5 false false (.hubcap
    (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 4 (.one 4 2 (.one 5 4 (.one 6 4 (.one 7 5 (.one 8 4 (.one
    9 4 .nil))))))))))) (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 5 (.one 4 3 (.one 7 5 (.two
    5 6 7 (.two 8 9 7 .nil)))))))))))))))) (.split .spoke 3 6 false false (.similar 0 1 true)
    (.split .hat 4 5 true false .reducible (.split .hat 5 5 true false .reducible (.hubcap (.one 0
    4 (.one 1 5 (.one 2 4 (.one 3 3 (.one 4 2 (.one 5 4 (.one 6 4 (.one 7 5 (.one 8 4 (.one 9 4
    .nil)))))))))))))))))))))

theorem hole128_ok :
    checkScript theRedpart theDruleFork [] c2holes goal128.1 goal128.2.1 goal128.2.2 hole128 =
      true := by
  decide +kernel

/-- Goal of hole 129 of the hub size 10 presentation. -/
def goal129 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 .nil)))))))))),
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))))

/-- Hole 129 of the hub size 10 presentation. -/
def hole129 : Script :=
  (.split .spoke 7 5 false false (.similar 0 4 false) (.split .spoke 3 6 true false .reducible
    (.split .spoke 9 6 true false .reducible (.hubcap (.one 0 4 (.one 1 5 (.one 2 4 (.one 3 2 (.one
    4 4 (.one 5 5 (.one 6 5 (.one 7 5 (.one 8 4 (.one 9 2 .nil))))))))))))))

theorem hole129_ok :
    checkScript theRedpart theDruleFork [] c2holes goal129.1 goal129.2.1 goal129.2.2 hole129 =
      true := by
  decide +kernel

/-- Goal of hole 130 of the hub size 10 presentation. -/
def goal130 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 .nil)))))))))), (.cons .pr55 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil)))))))))))

/-- Hole 130 of the hub size 10 presentation. -/
def hole130 : Script :=
  (.split .spoke 5 5 false false (.similar 0 6 false) (.split .spoke 1 6 true false .reducible
    (.split .spoke 7 6 true false .reducible (.similar 0 8 false))))

theorem hole130_ok :
    checkScript theRedpart theDruleFork [] c2holes goal130.1 goal130.2.1 goal130.2.2 hole130 =
      true := by
  decide +kernel

/-- Goal of hole 131 of the hub size 10 presentation. -/
def goal131 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59
    .nil))))))))))], (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil)))))))))), (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))))))

/-- Hole 131 of the hub size 10 presentation. -/
def hole131 : Script :=
  (.split .spoke 0 5 false false (.similar 0 1 false) (.split .spoke 1 5 false false (.similar 0 2
    false) (.split .spoke 2 5 false false (.similar 0 3 false) (.split .spoke 3 5 false false
    (.similar 0 4 false) (.split .spoke 4 5 false false (.similar 0 5 false) (.split .spoke 5 5
    false false (.similar 0 6 false) (.split .spoke 6 5 false false (.similar 0 7 false) (.split
    .spoke 7 5 false false (.similar 0 8 false) (.split .spoke 8 5 false false (.similar 0 9 false)
    .reducible)))))))))

theorem hole131_ok :
    checkScript theRedpart theDruleFork [] c2holes goal131.1 goal131.2.1 goal131.2.2 hole131 =
      true := by
  decide +kernel

/-- The goals of the holes of part 4. -/
def part4Holes : List ScriptGoal :=
  [goal126, goal127, goal128, goal129, goal130, goal131]

theorem part4Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part4Holes, g.Holds := by
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole126_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole127_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole128_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole129_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole130_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨ScriptGoal.holds_of_check h c2holes_ok hole131_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present10
