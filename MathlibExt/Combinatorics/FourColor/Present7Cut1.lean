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

public import MathlibExt.Combinatorics.FourColor.PresentData

/-!
# Presentation for hub size 7, hubcap search part 1

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): subtrees of the discharging searches of heavy hubcaps of the presentation for
hub size 7, each checked by the kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Cut subtree 0 of a hubcap search of the hub size 7 presentation. -/
def c2e0 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 .nil))))))), 2, 4, [.right, .left])

theorem c2e0_ok :
    c2At c2e0.1.size theRedpart (theDruleFork c2e0.1.size).1
      (theDruleFork c2e0.1.size).2 c2e0 = true := by
  decide +kernel

/-- Cut subtree 1 of a hubcap search of the hub size 7 presentation. -/
def c2e1 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 .nil))))))), 2, 4, [.right, .right, .left])

theorem c2e1_ok :
    c2At c2e1.1.size theRedpart (theDruleFork c2e1.1.size).1
      (theDruleFork c2e1.1.size).2 c2e1 = true := by
  decide +kernel

/-- Cut subtree 2 of a hubcap search of the hub size 7 presentation. -/
def c2e2 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 .nil))))))), 2, 4, [.right, .right, .right])

theorem c2e2_ok :
    c2At c2e2.1.size theRedpart (theDruleFork c2e2.1.size).1
      (theDruleFork c2e2.1.size).2 c2e2 = true := by
  decide +kernel

/-- Cut subtree 3 of a hubcap search of the hub size 7 presentation. -/
def c2e3 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 .nil))))))), 2, 4, [.right, .left])

theorem c2e3_ok :
    c2At c2e3.1.size theRedpart (theDruleFork c2e3.1.size).1
      (theDruleFork c2e3.1.size).2 c2e3 = true := by
  decide +kernel

/-- Cut subtree 4 of a hubcap search of the hub size 7 presentation. -/
def c2e4 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr55 (.cons .pr77 .pr56 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 .nil))))))), 2, 4, [.right, .right])

theorem c2e4_ok :
    c2At c2e4.1.size theRedpart (theDruleFork c2e4.1.size).1
      (theDruleFork c2e4.1.size).2 c2e4 = true := by
  decide +kernel

/-- Cut subtree 5 of a hubcap search of the hub size 7 presentation. -/
def c2e5 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr55 .nil))))))), 2, 1, [.left])

theorem c2e5_ok :
    c2At c2e5.1.size theRedpart (theDruleFork c2e5.1.size).1
      (theDruleFork c2e5.1.size).2 c2e5 = true := by
  decide +kernel

/-- Cut subtree 6 of a hubcap search of the hub size 7 presentation. -/
def c2e6 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr55 .nil))))))), 2, 1, [.right, .left])

theorem c2e6_ok :
    c2At c2e6.1.size theRedpart (theDruleFork c2e6.1.size).1
      (theDruleFork c2e6.1.size).2 c2e6 = true := by
  decide +kernel

/-- Cut subtree 7 of a hubcap search of the hub size 7 presentation. -/
def c2e7 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr55 .nil))))))), 2, 1, [.right, .right, .left])

theorem c2e7_ok :
    c2At c2e7.1.size theRedpart (theDruleFork c2e7.1.size).1
      (theDruleFork c2e7.1.size).2 c2e7 = true := by
  decide +kernel

/-- Cut subtree 8 of a hubcap search of the hub size 7 presentation. -/
def c2e8 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr55 .nil))))))), 2, 1, [.right, .right, .right, .left])

theorem c2e8_ok :
    c2At c2e8.1.size theRedpart (theDruleFork c2e8.1.size).1
      (theDruleFork c2e8.1.size).2 c2e8 = true := by
  decide +kernel

/-- Cut subtree 9 of a hubcap search of the hub size 7 presentation. -/
def c2e9 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr55 .nil))))))), 2, 1, [.right, .right, .right, .right,
    .left])

theorem c2e9_ok :
    c2At c2e9.1.size theRedpart (theDruleFork c2e9.1.size).1
      (theDruleFork c2e9.1.size).2 c2e9 = true := by
  decide +kernel

/-- Cut subtree 10 of a hubcap search of the hub size 7 presentation. -/
def c2e10 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr55 .nil))))))), 2, 1, [.right, .right, .right, .right,
    .right])

theorem c2e10_ok :
    c2At c2e10.1.size theRedpart (theDruleFork c2e10.1.size).1
      (theDruleFork c2e10.1.size).2 c2e10 = true := by
  decide +kernel

/-- Cut subtree 11 of a hubcap search of the hub size 7 presentation. -/
def c2e11 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 .nil))))))), 2, 4, [.left])

theorem c2e11_ok :
    c2At c2e11.1.size theRedpart (theDruleFork c2e11.1.size).1
      (theDruleFork c2e11.1.size).2 c2e11 = true := by
  decide +kernel

/-- Cut subtree 12 of a hubcap search of the hub size 7 presentation. -/
def c2e12 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 .nil))))))), 2, 4, [.right, .left])

theorem c2e12_ok :
    c2At c2e12.1.size theRedpart (theDruleFork c2e12.1.size).1
      (theDruleFork c2e12.1.size).2 c2e12 = true := by
  decide +kernel

/-- Cut subtree 13 of a hubcap search of the hub size 7 presentation. -/
def c2e13 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 .nil))))))), 2, 4, [.right, .right, .left])

theorem c2e13_ok :
    c2At c2e13.1.size theRedpart (theDruleFork c2e13.1.size).1
      (theDruleFork c2e13.1.size).2 c2e13 = true := by
  decide +kernel

/-- Cut subtree 14 of a hubcap search of the hub size 7 presentation. -/
def c2e14 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr69 (.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 .nil))))))), 2, 4, [.right, .right, .right])

theorem c2e14_ok :
    c2At c2e14.1.size theRedpart (theDruleFork c2e14.1.size).1
      (theDruleFork c2e14.1.size).2 c2e14 = true := by
  decide +kernel

/-- The cut subtrees of part 1. -/
def cut1Entries : List (Part × ℕ × ℤ × List C2Dir) :=
  [c2e0, c2e1, c2e2, c2e3, c2e4, c2e5, c2e6, c2e7, c2e8, c2e9, c2e10, c2e11, c2e12, c2e13, c2e14]

theorem cut1Entries_ok : ∀ e ∈ cut1Entries,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
  refine List.forall_mem_cons.2 ⟨c2e0_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e1_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e2_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e3_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e4_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e5_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e6_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e7_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e8_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e9_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e10_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e11_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e12_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e13_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e14_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present7
