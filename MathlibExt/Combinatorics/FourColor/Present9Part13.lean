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
# Presentation for hub size 9, part 13

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): subtrees of the presentation script for hub size 9, each checked by the
kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Goal of hole 501 of the hub size 9 presentation. -/
def goal501 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 501 of the hub size 9 presentation. -/
def hole501 : Script :=
  (.hubcap (.one 0 4 (.one 3 3 (.one 4 4 (.one 7 4 (.one 8 4 (.two 1 2 5 (.two 5 6 6 .nil))))))))

theorem hole501_ok :
    checkScript theRedpart theDruleFork [] c2holes goal501.1 goal501.2.1 goal501.2.2 hole501 =
      true := by
  decide +kernel

/-- Goal of hole 502 of the hub size 9 presentation. -/
def goal502 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 502 of the hub size 9 presentation. -/
def hole502 : Script :=
  (.hubcap (.one 0 4 (.one 3 3 (.one 8 4 (.two 1 2 7 (.two 4 5 5 (.two 6 7 7 .nil)))))))

theorem hole502_ok :
    checkScript theRedpart theDruleFork [] c2holes goal502.1 goal502.2.1 goal502.2.2 hole502 =
      true := by
  decide +kernel

/-- Goal of hole 503 of the hub size 9 presentation. -/
def goal503 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 503 of the hub size 9 presentation. -/
def hole503 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 8 4 (.two 1 2 7 (.two 4 5 6 (.two 6 7 5 .nil)))))))

theorem hole503_ok :
    checkScript theRedpart theDruleFork [] c2holes goal503.1 goal503.2.1 goal503.2.2 hole503 =
      true := by
  decide +kernel

/-- Goal of hole 504 of the hub size 9 presentation. -/
def goal504 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 504 of the hub size 9 presentation. -/
def hole504 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 8 4 (.two 1 2 7 (.two 4 5 5 (.two 6 7 6 .nil)))))))

theorem hole504_ok :
    checkScript theRedpart theDruleFork [] c2holes goal504.1 goal504.2.1 goal504.2.2 hole504 =
      true := by
  decide +kernel

/-- Goal of hole 505 of the hub size 9 presentation. -/
def goal505 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 505 of the hub size 9 presentation. -/
def hole505 : Script :=
  (.hubcap (.one 0 4 (.one 3 4 (.one 8 3 (.two 1 2 7 (.two 4 5 7 (.two 6 7 5 .nil)))))))

theorem hole505_ok :
    checkScript theRedpart theDruleFork [] c2holes goal505.1 goal505.2.1 goal505.2.2 hole505 =
      true := by
  decide +kernel

/-- Goal of hole 506 of the hub size 9 presentation. -/
def goal506 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr79 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 506 of the hub size 9 presentation. -/
def hole506 : Script :=
  (.hubcap (.one 0 3 (.one 3 4 (.one 4 4 (.one 7 4 (.one 8 4 (.two 1 2 5 (.two 5 6 6 .nil))))))))

theorem hole506_ok :
    checkScript theRedpart theDruleFork [] c2holes goal506.1 goal506.2.1 goal506.2.2 hole506 =
      true := by
  decide +kernel

/-- Goal of hole 507 of the hub size 9 presentation. -/
def goal507 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr79 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr79 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 507 of the hub size 9 presentation. -/
def hole507 : Script :=
  (.hubcap (.one 2 3 (.one 3 4 (.one 4 4 (.one 7 4 (.one 8 4 (.two 0 1 5 (.two 5 6 6 .nil))))))))

theorem hole507_ok :
    checkScript theRedpart theDruleFork [] c2holes goal507.1 goal507.2.1 goal507.2.2 hole507 =
      true := by
  decide +kernel

/-- Goal of hole 508 of the hub size 9 presentation. -/
def goal508 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr66 .pr59 (.cons .pr67 .pr56 (.cons .pr66 .pr56 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 508 of the hub size 9 presentation. -/
def hole508 : Script :=
  (.split .hat 3 5 false false (.hubcap (.one 0 4 (.one 3 3 (.one 8 4 (.two 1 2 6 (.two 4 5 6 (.two
    6 7 7 .nil))))))) (.split .fan1 2 5 true false .reducible (.split .hat 4 5 false false (.hubcap
    (.one 0 4 (.one 3 3 (.one 4 3 (.one 5 3 (.one 8 4 (.two 1 2 6 (.two 6 7 7 .nil)))))))) (.split
    .fan1 4 5 true false .reducible (.split .hat 6 6 false false (.hubcap (.one 0 4 (.one 1 4 (.one
    2 4 (.one 3 4 (.one 8 4 (.two 4 5 5 (.two 6 7 5 .nil)))))))) (.split .hat 7 6 false false
    (.hubcap (.one 0 4 (.one 3 4 (.one 7 3 (.one 8 4 (.two 1 2 7 (.two 4 5 7 (.two 4 6 5 (.two 5 6
    5 .nil))))))))) (.split .hat 5 6 false false (.hubcap (.one 0 4 (.one 3 4 (.one 4 3 (.two 1 2 7
    (.two 5 8 5 (.two 6 7 7 .nil))))))) (.split .fan1 5 5 true false .reducible (.split .spoke 1 6
    false false (.hubcap (.one 0 3 (.one 1 3 (.one 2 3 (.one 3 4 (.one 4 4 (.two 5 8 7 (.two 6 7 6
    .nil)))))))) (.split .fan1 1 5 true false .reducible (.split .hat 8 5 false false (.hubcap
    (.one 0 3 (.one 1 4 (.one 2 4 (.one 3 4 (.one 8 3 (.two 4 5 7 (.two 6 7 5 .nil)))))))) (.split
    .fan1 7 5 true false .reducible (.split .hat 0 5 false false (.hubcap (.one 0 3 (.one 1 4 (.one
    2 4 (.one 3 4 (.one 8 3 (.two 4 5 7 (.two 6 7 5 .nil)))))))) (.split .fan1 0 5 true false
    .reducible (.split .fan1 6 5 true false .reducible (.split .hat 1 5 false false (.hubcap (.one
    0 3 (.one 3 4 (.one 8 4 (.two 1 2 7 (.two 4 5 6 (.two 6 7 6 .nil))))))) (.hubcap (.one 0 4
    (.one 3 4 (.one 8 4 (.two 1 2 6 (.two 4 5 6 (.two 6 7 6 .nil)))))))))))))))))))))))

theorem hole508_ok :
    checkScript theRedpart theDruleFork [] c2holes goal508.1 goal508.2.1 goal508.2.2 hole508 =
      true := by
  decide +kernel

/-- Goal of hole 509 of the hub size 9 presentation. -/
def goal509 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil))))))))),
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))))

/-- Hole 509 of the hub size 9 presentation. -/
def hole509 : Script :=
  (.split .spoke 4 5 true false (.similar 0 5 false) (.hubcap (.one 0 4 (.one 7 4 (.one 8 4 (.two 1
    2 6 (.two 3 4 6 (.two 5 6 6 .nil))))))))

theorem hole509_ok :
    checkScript theRedpart theDruleFork [] c2holes goal509.1 goal509.2.1 goal509.2.2 hole509 =
      true := by
  decide +kernel

/-- Goal of hole 510 of the hub size 9 presentation. -/
def goal510 : ScriptGoal :=
  ([(.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 .nil)))))))))],
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 .nil))))))))),
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr69 .pr59 .nil))))))))))

/-- Hole 510 of the hub size 9 presentation. -/
def hole510 : Script :=
  (.split .spoke 0 5 true false (.similar 0 1 false) (.split .spoke 1 5 true false (.similar 0 2
    false) (.split .spoke 2 5 true false (.similar 0 3 false) (.split .spoke 3 5 true false
    (.similar 0 4 false) (.split .spoke 4 5 true false (.similar 0 5 false) (.split .spoke 5 5 true
    false (.similar 0 6 false) (.split .spoke 6 5 true false (.similar 0 7 false) (.split .spoke 7
    5 true false (.similar 0 8 false) (.hubcap (.one 0 4 (.one 1 4 (.one 2 4 (.two 3 4 6 (.two 5 6
    6 (.two 7 8 6 .nil)))))))))))))))

theorem hole510_ok :
    checkScript theRedpart theDruleFork [] c2holes goal510.1 goal510.2.1 goal510.2.2 hole510 =
      true := by
  decide +kernel

/-- The goals of the holes of part 13. -/
def part13Holes : List ScriptGoal :=
  [goal501, goal502, goal503, goal504, goal505, goal506, goal507, goal508, goal509, goal510]

theorem part13Holes_holds (h : CheckHyps theRedpart theDruleFork) :
    ∀ g ∈ part13Holes, g.Holds := by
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present9
