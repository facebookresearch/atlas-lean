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

public import MathlibExt.Combinatorics.FourColor.PresentData

/-!
# Presentation for hub size 10, hubcap search part 1

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present10.v`): subtrees of the discharging searches of heavy hubcaps of the presentation for
hub size 10, each checked by the kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present10

/-- Cut subtree 0 of a hubcap search of the hub size 10 presentation. -/
def c2e0 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.left])

theorem c2e0_ok :
    c2At c2e0.1.size theRedpart (theDruleFork c2e0.1.size).1
      (theDruleFork c2e0.1.size).2 c2e0 = true := by
  decide +kernel

/-- Cut subtree 1 of a hubcap search of the hub size 10 presentation. -/
def c2e1 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .left])

theorem c2e1_ok :
    c2At c2e1.1.size theRedpart (theDruleFork c2e1.1.size).1
      (theDruleFork c2e1.1.size).2 c2e1 = true := by
  decide +kernel

/-- Cut subtree 2 of a hubcap search of the hub size 10 presentation. -/
def c2e2 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .left])

theorem c2e2_ok :
    c2At c2e2.1.size theRedpart (theDruleFork c2e2.1.size).1
      (theDruleFork c2e2.1.size).2 c2e2 = true := by
  decide +kernel

/-- Cut subtree 3 of a hubcap search of the hub size 10 presentation. -/
def c2e3 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .left])

theorem c2e3_ok :
    c2At c2e3.1.size theRedpart (theDruleFork c2e3.1.size).1
      (theDruleFork c2e3.1.size).2 c2e3 = true := by
  decide +kernel

/-- Cut subtree 4 of a hubcap search of the hub size 10 presentation. -/
def c2e4 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .left])

theorem c2e4_ok :
    c2At c2e4.1.size theRedpart (theDruleFork c2e4.1.size).1
      (theDruleFork c2e4.1.size).2 c2e4 = true := by
  decide +kernel

/-- Cut subtree 5 of a hubcap search of the hub size 10 presentation. -/
def c2e5 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .left])

theorem c2e5_ok :
    c2At c2e5.1.size theRedpart (theDruleFork c2e5.1.size).1
      (theDruleFork c2e5.1.size).2 c2e5 = true := by
  decide +kernel

/-- Cut subtree 6 of a hubcap search of the hub size 10 presentation. -/
def c2e6 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e6_ok :
    c2At c2e6.1.size theRedpart (theDruleFork c2e6.1.size).1
      (theDruleFork c2e6.1.size).2 c2e6 = true := by
  decide +kernel

/-- Cut subtree 7 of a hubcap search of the hub size 10 presentation. -/
def c2e7 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e7_ok :
    c2At c2e7.1.size theRedpart (theDruleFork c2e7.1.size).1
      (theDruleFork c2e7.1.size).2 c2e7 = true := by
  decide +kernel

/-- Cut subtree 8 of a hubcap search of the hub size 10 presentation. -/
def c2e8 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e8_ok :
    c2At c2e8.1.size theRedpart (theDruleFork c2e8.1.size).1
      (theDruleFork c2e8.1.size).2 c2e8 = true := by
  decide +kernel

/-- Cut subtree 9 of a hubcap search of the hub size 10 presentation. -/
def c2e9 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e9_ok :
    c2At c2e9.1.size theRedpart (theDruleFork c2e9.1.size).1
      (theDruleFork c2e9.1.size).2 c2e9 = true := by
  decide +kernel

/-- Cut subtree 10 of a hubcap search of the hub size 10 presentation. -/
def c2e10 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e10_ok :
    c2At c2e10.1.size theRedpart (theDruleFork c2e10.1.size).1
      (theDruleFork c2e10.1.size).2 c2e10 = true := by
  decide +kernel

/-- Cut subtree 11 of a hubcap search of the hub size 10 presentation. -/
def c2e11 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e11_ok :
    c2At c2e11.1.size theRedpart (theDruleFork c2e11.1.size).1
      (theDruleFork c2e11.1.size).2 c2e11 = true := by
  decide +kernel

/-- Cut subtree 12 of a hubcap search of the hub size 10 presentation. -/
def c2e12 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e12_ok :
    c2At c2e12.1.size theRedpart (theDruleFork c2e12.1.size).1
      (theDruleFork c2e12.1.size).2 c2e12 = true := by
  decide +kernel

/-- Cut subtree 13 of a hubcap search of the hub size 10 presentation. -/
def c2e13 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .left])

theorem c2e13_ok :
    c2At c2e13.1.size theRedpart (theDruleFork c2e13.1.size).1
      (theDruleFork c2e13.1.size).2 c2e13 = true := by
  decide +kernel

/-- Cut subtree 14 of a hubcap search of the hub size 10 presentation. -/
def c2e14 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e14_ok :
    c2At c2e14.1.size theRedpart (theDruleFork c2e14.1.size).1
      (theDruleFork c2e14.1.size).2 c2e14 = true := by
  decide +kernel

/-- Cut subtree 15 of a hubcap search of the hub size 10 presentation. -/
def c2e15 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e15_ok :
    c2At c2e15.1.size theRedpart (theDruleFork c2e15.1.size).1
      (theDruleFork c2e15.1.size).2 c2e15 = true := by
  decide +kernel

/-- Cut subtree 16 of a hubcap search of the hub size 10 presentation. -/
def c2e16 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e16_ok :
    c2At c2e16.1.size theRedpart (theDruleFork c2e16.1.size).1
      (theDruleFork c2e16.1.size).2 c2e16 = true := by
  decide +kernel

/-- Cut subtree 17 of a hubcap search of the hub size 10 presentation. -/
def c2e17 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e17_ok :
    c2At c2e17.1.size theRedpart (theDruleFork c2e17.1.size).1
      (theDruleFork c2e17.1.size).2 c2e17 = true := by
  decide +kernel

/-- Cut subtree 18 of a hubcap search of the hub size 10 presentation. -/
def c2e18 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e18_ok :
    c2At c2e18.1.size theRedpart (theDruleFork c2e18.1.size).1
      (theDruleFork c2e18.1.size).2 c2e18 = true := by
  decide +kernel

/-- Cut subtree 19 of a hubcap search of the hub size 10 presentation. -/
def c2e19 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e19_ok :
    c2At c2e19.1.size theRedpart (theDruleFork c2e19.1.size).1
      (theDruleFork c2e19.1.size).2 c2e19 = true := by
  decide +kernel

/-- Cut subtree 20 of a hubcap search of the hub size 10 presentation. -/
def c2e20 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e20_ok :
    c2At c2e20.1.size theRedpart (theDruleFork c2e20.1.size).1
      (theDruleFork c2e20.1.size).2 c2e20 = true := by
  decide +kernel

/-- Cut subtree 21 of a hubcap search of the hub size 10 presentation. -/
def c2e21 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e21_ok :
    c2At c2e21.1.size theRedpart (theDruleFork c2e21.1.size).1
      (theDruleFork c2e21.1.size).2 c2e21 = true := by
  decide +kernel

/-- Cut subtree 22 of a hubcap search of the hub size 10 presentation. -/
def c2e22 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e22_ok :
    c2At c2e22.1.size theRedpart (theDruleFork c2e22.1.size).1
      (theDruleFork c2e22.1.size).2 c2e22 = true := by
  decide +kernel

/-- Cut subtree 23 of a hubcap search of the hub size 10 presentation. -/
def c2e23 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right])

theorem c2e23_ok :
    c2At c2e23.1.size theRedpart (theDruleFork c2e23.1.size).1
      (theDruleFork c2e23.1.size).2 c2e23 = true := by
  decide +kernel

/-- Cut subtree 24 of a hubcap search of the hub size 10 presentation. -/
def c2e24 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.left])

theorem c2e24_ok :
    c2At c2e24.1.size theRedpart (theDruleFork c2e24.1.size).1
      (theDruleFork c2e24.1.size).2 c2e24 = true := by
  decide +kernel

/-- Cut subtree 25 of a hubcap search of the hub size 10 presentation. -/
def c2e25 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .left])

theorem c2e25_ok :
    c2At c2e25.1.size theRedpart (theDruleFork c2e25.1.size).1
      (theDruleFork c2e25.1.size).2 c2e25 = true := by
  decide +kernel

/-- Cut subtree 26 of a hubcap search of the hub size 10 presentation. -/
def c2e26 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .left])

theorem c2e26_ok :
    c2At c2e26.1.size theRedpart (theDruleFork c2e26.1.size).1
      (theDruleFork c2e26.1.size).2 c2e26 = true := by
  decide +kernel

/-- Cut subtree 27 of a hubcap search of the hub size 10 presentation. -/
def c2e27 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .left])

theorem c2e27_ok :
    c2At c2e27.1.size theRedpart (theDruleFork c2e27.1.size).1
      (theDruleFork c2e27.1.size).2 c2e27 = true := by
  decide +kernel

/-- Cut subtree 28 of a hubcap search of the hub size 10 presentation. -/
def c2e28 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .left])

theorem c2e28_ok :
    c2At c2e28.1.size theRedpart (theDruleFork c2e28.1.size).1
      (theDruleFork c2e28.1.size).2 c2e28 = true := by
  decide +kernel

/-- Cut subtree 29 of a hubcap search of the hub size 10 presentation. -/
def c2e29 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .left])

theorem c2e29_ok :
    c2At c2e29.1.size theRedpart (theDruleFork c2e29.1.size).1
      (theDruleFork c2e29.1.size).2 c2e29 = true := by
  decide +kernel

/-- Cut subtree 30 of a hubcap search of the hub size 10 presentation. -/
def c2e30 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e30_ok :
    c2At c2e30.1.size theRedpart (theDruleFork c2e30.1.size).1
      (theDruleFork c2e30.1.size).2 c2e30 = true := by
  decide +kernel

/-- Cut subtree 31 of a hubcap search of the hub size 10 presentation. -/
def c2e31 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e31_ok :
    c2At c2e31.1.size theRedpart (theDruleFork c2e31.1.size).1
      (theDruleFork c2e31.1.size).2 c2e31 = true := by
  decide +kernel

/-- Cut subtree 32 of a hubcap search of the hub size 10 presentation. -/
def c2e32 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e32_ok :
    c2At c2e32.1.size theRedpart (theDruleFork c2e32.1.size).1
      (theDruleFork c2e32.1.size).2 c2e32 = true := by
  decide +kernel

/-- Cut subtree 33 of a hubcap search of the hub size 10 presentation. -/
def c2e33 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e33_ok :
    c2At c2e33.1.size theRedpart (theDruleFork c2e33.1.size).1
      (theDruleFork c2e33.1.size).2 c2e33 = true := by
  decide +kernel

/-- Cut subtree 34 of a hubcap search of the hub size 10 presentation. -/
def c2e34 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e34_ok :
    c2At c2e34.1.size theRedpart (theDruleFork c2e34.1.size).1
      (theDruleFork c2e34.1.size).2 c2e34 = true := by
  decide +kernel

/-- Cut subtree 35 of a hubcap search of the hub size 10 presentation. -/
def c2e35 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e35_ok :
    c2At c2e35.1.size theRedpart (theDruleFork c2e35.1.size).1
      (theDruleFork c2e35.1.size).2 c2e35 = true := by
  decide +kernel

/-- Cut subtree 36 of a hubcap search of the hub size 10 presentation. -/
def c2e36 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e36_ok :
    c2At c2e36.1.size theRedpart (theDruleFork c2e36.1.size).1
      (theDruleFork c2e36.1.size).2 c2e36 = true := by
  decide +kernel

/-- Cut subtree 37 of a hubcap search of the hub size 10 presentation. -/
def c2e37 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .left])

theorem c2e37_ok :
    c2At c2e37.1.size theRedpart (theDruleFork c2e37.1.size).1
      (theDruleFork c2e37.1.size).2 c2e37 = true := by
  decide +kernel

/-- Cut subtree 38 of a hubcap search of the hub size 10 presentation. -/
def c2e38 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e38_ok :
    c2At c2e38.1.size theRedpart (theDruleFork c2e38.1.size).1
      (theDruleFork c2e38.1.size).2 c2e38 = true := by
  decide +kernel

/-- Cut subtree 39 of a hubcap search of the hub size 10 presentation. -/
def c2e39 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e39_ok :
    c2At c2e39.1.size theRedpart (theDruleFork c2e39.1.size).1
      (theDruleFork c2e39.1.size).2 c2e39 = true := by
  decide +kernel

/-- Cut subtree 40 of a hubcap search of the hub size 10 presentation. -/
def c2e40 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e40_ok :
    c2At c2e40.1.size theRedpart (theDruleFork c2e40.1.size).1
      (theDruleFork c2e40.1.size).2 c2e40 = true := by
  decide +kernel

/-- Cut subtree 41 of a hubcap search of the hub size 10 presentation. -/
def c2e41 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e41_ok :
    c2At c2e41.1.size theRedpart (theDruleFork c2e41.1.size).1
      (theDruleFork c2e41.1.size).2 c2e41 = true := by
  decide +kernel

/-- Cut subtree 42 of a hubcap search of the hub size 10 presentation. -/
def c2e42 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e42_ok :
    c2At c2e42.1.size theRedpart (theDruleFork c2e42.1.size).1
      (theDruleFork c2e42.1.size).2 c2e42 = true := by
  decide +kernel

/-- Cut subtree 43 of a hubcap search of the hub size 10 presentation. -/
def c2e43 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e43_ok :
    c2At c2e43.1.size theRedpart (theDruleFork c2e43.1.size).1
      (theDruleFork c2e43.1.size).2 c2e43 = true := by
  decide +kernel

/-- Cut subtree 44 of a hubcap search of the hub size 10 presentation. -/
def c2e44 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e44_ok :
    c2At c2e44.1.size theRedpart (theDruleFork c2e44.1.size).1
      (theDruleFork c2e44.1.size).2 c2e44 = true := by
  decide +kernel

/-- Cut subtree 45 of a hubcap search of the hub size 10 presentation. -/
def c2e45 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right])

theorem c2e45_ok :
    c2At c2e45.1.size theRedpart (theDruleFork c2e45.1.size).1
      (theDruleFork c2e45.1.size).2 c2e45 = true := by
  decide +kernel

/-- Cut subtree 46 of a hubcap search of the hub size 10 presentation. -/
def c2e46 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 9, [.left])

theorem c2e46_ok :
    c2At c2e46.1.size theRedpart (theDruleFork c2e46.1.size).1
      (theDruleFork c2e46.1.size).2 c2e46 = true := by
  decide +kernel

/-- Cut subtree 47 of a hubcap search of the hub size 10 presentation. -/
def c2e47 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 9, [.right, .left])

theorem c2e47_ok :
    c2At c2e47.1.size theRedpart (theDruleFork c2e47.1.size).1
      (theDruleFork c2e47.1.size).2 c2e47 = true := by
  decide +kernel

/-- Cut subtree 48 of a hubcap search of the hub size 10 presentation. -/
def c2e48 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .left])

theorem c2e48_ok :
    c2At c2e48.1.size theRedpart (theDruleFork c2e48.1.size).1
      (theDruleFork c2e48.1.size).2 c2e48 = true := by
  decide +kernel

/-- Cut subtree 49 of a hubcap search of the hub size 10 presentation. -/
def c2e49 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .left])

theorem c2e49_ok :
    c2At c2e49.1.size theRedpart (theDruleFork c2e49.1.size).1
      (theDruleFork c2e49.1.size).2 c2e49 = true := by
  decide +kernel

/-- Cut subtree 50 of a hubcap search of the hub size 10 presentation. -/
def c2e50 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .left])

theorem c2e50_ok :
    c2At c2e50.1.size theRedpart (theDruleFork c2e50.1.size).1
      (theDruleFork c2e50.1.size).2 c2e50 = true := by
  decide +kernel

/-- Cut subtree 51 of a hubcap search of the hub size 10 presentation. -/
def c2e51 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .left])

theorem c2e51_ok :
    c2At c2e51.1.size theRedpart (theDruleFork c2e51.1.size).1
      (theDruleFork c2e51.1.size).2 c2e51 = true := by
  decide +kernel

/-- Cut subtree 52 of a hubcap search of the hub size 10 presentation. -/
def c2e52 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e52_ok :
    c2At c2e52.1.size theRedpart (theDruleFork c2e52.1.size).1
      (theDruleFork c2e52.1.size).2 c2e52 = true := by
  decide +kernel

/-- Cut subtree 53 of a hubcap search of the hub size 10 presentation. -/
def c2e53 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr69 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right])

theorem c2e53_ok :
    c2At c2e53.1.size theRedpart (theDruleFork c2e53.1.size).1
      (theDruleFork c2e53.1.size).2 c2e53 = true := by
  decide +kernel

/-- Cut subtree 54 of a hubcap search of the hub size 10 presentation. -/
def c2e54 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.left])

theorem c2e54_ok :
    c2At c2e54.1.size theRedpart (theDruleFork c2e54.1.size).1
      (theDruleFork c2e54.1.size).2 c2e54 = true := by
  decide +kernel

/-- Cut subtree 55 of a hubcap search of the hub size 10 presentation. -/
def c2e55 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .left])

theorem c2e55_ok :
    c2At c2e55.1.size theRedpart (theDruleFork c2e55.1.size).1
      (theDruleFork c2e55.1.size).2 c2e55 = true := by
  decide +kernel

/-- Cut subtree 56 of a hubcap search of the hub size 10 presentation. -/
def c2e56 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .left])

theorem c2e56_ok :
    c2At c2e56.1.size theRedpart (theDruleFork c2e56.1.size).1
      (theDruleFork c2e56.1.size).2 c2e56 = true := by
  decide +kernel

/-- Cut subtree 57 of a hubcap search of the hub size 10 presentation. -/
def c2e57 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .left])

theorem c2e57_ok :
    c2At c2e57.1.size theRedpart (theDruleFork c2e57.1.size).1
      (theDruleFork c2e57.1.size).2 c2e57 = true := by
  decide +kernel

/-- Cut subtree 58 of a hubcap search of the hub size 10 presentation. -/
def c2e58 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .left])

theorem c2e58_ok :
    c2At c2e58.1.size theRedpart (theDruleFork c2e58.1.size).1
      (theDruleFork c2e58.1.size).2 c2e58 = true := by
  decide +kernel

/-- Cut subtree 59 of a hubcap search of the hub size 10 presentation. -/
def c2e59 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .left])

theorem c2e59_ok :
    c2At c2e59.1.size theRedpart (theDruleFork c2e59.1.size).1
      (theDruleFork c2e59.1.size).2 c2e59 = true := by
  decide +kernel

/-- Cut subtree 60 of a hubcap search of the hub size 10 presentation. -/
def c2e60 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e60_ok :
    c2At c2e60.1.size theRedpart (theDruleFork c2e60.1.size).1
      (theDruleFork c2e60.1.size).2 c2e60 = true := by
  decide +kernel

/-- Cut subtree 61 of a hubcap search of the hub size 10 presentation. -/
def c2e61 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e61_ok :
    c2At c2e61.1.size theRedpart (theDruleFork c2e61.1.size).1
      (theDruleFork c2e61.1.size).2 c2e61 = true := by
  decide +kernel

/-- Cut subtree 62 of a hubcap search of the hub size 10 presentation. -/
def c2e62 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e62_ok :
    c2At c2e62.1.size theRedpart (theDruleFork c2e62.1.size).1
      (theDruleFork c2e62.1.size).2 c2e62 = true := by
  decide +kernel

/-- Cut subtree 63 of a hubcap search of the hub size 10 presentation. -/
def c2e63 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e63_ok :
    c2At c2e63.1.size theRedpart (theDruleFork c2e63.1.size).1
      (theDruleFork c2e63.1.size).2 c2e63 = true := by
  decide +kernel

/-- Cut subtree 64 of a hubcap search of the hub size 10 presentation. -/
def c2e64 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e64_ok :
    c2At c2e64.1.size theRedpart (theDruleFork c2e64.1.size).1
      (theDruleFork c2e64.1.size).2 c2e64 = true := by
  decide +kernel

/-- Cut subtree 65 of a hubcap search of the hub size 10 presentation. -/
def c2e65 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e65_ok :
    c2At c2e65.1.size theRedpart (theDruleFork c2e65.1.size).1
      (theDruleFork c2e65.1.size).2 c2e65 = true := by
  decide +kernel

/-- Cut subtree 66 of a hubcap search of the hub size 10 presentation. -/
def c2e66 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e66_ok :
    c2At c2e66.1.size theRedpart (theDruleFork c2e66.1.size).1
      (theDruleFork c2e66.1.size).2 c2e66 = true := by
  decide +kernel

/-- Cut subtree 67 of a hubcap search of the hub size 10 presentation. -/
def c2e67 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .left])

theorem c2e67_ok :
    c2At c2e67.1.size theRedpart (theDruleFork c2e67.1.size).1
      (theDruleFork c2e67.1.size).2 c2e67 = true := by
  decide +kernel

/-- Cut subtree 68 of a hubcap search of the hub size 10 presentation. -/
def c2e68 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e68_ok :
    c2At c2e68.1.size theRedpart (theDruleFork c2e68.1.size).1
      (theDruleFork c2e68.1.size).2 c2e68 = true := by
  decide +kernel

/-- Cut subtree 69 of a hubcap search of the hub size 10 presentation. -/
def c2e69 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e69_ok :
    c2At c2e69.1.size theRedpart (theDruleFork c2e69.1.size).1
      (theDruleFork c2e69.1.size).2 c2e69 = true := by
  decide +kernel

/-- Cut subtree 70 of a hubcap search of the hub size 10 presentation. -/
def c2e70 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e70_ok :
    c2At c2e70.1.size theRedpart (theDruleFork c2e70.1.size).1
      (theDruleFork c2e70.1.size).2 c2e70 = true := by
  decide +kernel

/-- Cut subtree 71 of a hubcap search of the hub size 10 presentation. -/
def c2e71 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e71_ok :
    c2At c2e71.1.size theRedpart (theDruleFork c2e71.1.size).1
      (theDruleFork c2e71.1.size).2 c2e71 = true := by
  decide +kernel

/-- Cut subtree 72 of a hubcap search of the hub size 10 presentation. -/
def c2e72 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 1, 6, [.left])

theorem c2e72_ok :
    c2At c2e72.1.size theRedpart (theDruleFork c2e72.1.size).1
      (theDruleFork c2e72.1.size).2 c2e72 = true := by
  decide +kernel

/-- Cut subtree 73 of a hubcap search of the hub size 10 presentation. -/
def c2e73 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 1, 6, [.right, .left])

theorem c2e73_ok :
    c2At c2e73.1.size theRedpart (theDruleFork c2e73.1.size).1
      (theDruleFork c2e73.1.size).2 c2e73 = true := by
  decide +kernel

/-- Cut subtree 74 of a hubcap search of the hub size 10 presentation. -/
def c2e74 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .left])

theorem c2e74_ok :
    c2At c2e74.1.size theRedpart (theDruleFork c2e74.1.size).1
      (theDruleFork c2e74.1.size).2 c2e74 = true := by
  decide +kernel

/-- Cut subtree 75 of a hubcap search of the hub size 10 presentation. -/
def c2e75 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .left])

theorem c2e75_ok :
    c2At c2e75.1.size theRedpart (theDruleFork c2e75.1.size).1
      (theDruleFork c2e75.1.size).2 c2e75 = true := by
  decide +kernel

/-- Cut subtree 76 of a hubcap search of the hub size 10 presentation. -/
def c2e76 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .left])

theorem c2e76_ok :
    c2At c2e76.1.size theRedpart (theDruleFork c2e76.1.size).1
      (theDruleFork c2e76.1.size).2 c2e76 = true := by
  decide +kernel

/-- Cut subtree 77 of a hubcap search of the hub size 10 presentation. -/
def c2e77 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .left])

theorem c2e77_ok :
    c2At c2e77.1.size theRedpart (theDruleFork c2e77.1.size).1
      (theDruleFork c2e77.1.size).2 c2e77 = true := by
  decide +kernel

/-- Cut subtree 78 of a hubcap search of the hub size 10 presentation. -/
def c2e78 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e78_ok :
    c2At c2e78.1.size theRedpart (theDruleFork c2e78.1.size).1
      (theDruleFork c2e78.1.size).2 c2e78 = true := by
  decide +kernel

/-- Cut subtree 79 of a hubcap search of the hub size 10 presentation. -/
def c2e79 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 1, 6, [.right, .right, .right, .right, .right, .right, .right])

theorem c2e79_ok :
    c2At c2e79.1.size theRedpart (theDruleFork c2e79.1.size).1
      (theDruleFork c2e79.1.size).2 c2e79 = true := by
  decide +kernel

/-- Cut subtree 80 of a hubcap search of the hub size 10 presentation. -/
def c2e80 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.left])

theorem c2e80_ok :
    c2At c2e80.1.size theRedpart (theDruleFork c2e80.1.size).1
      (theDruleFork c2e80.1.size).2 c2e80 = true := by
  decide +kernel

/-- Cut subtree 81 of a hubcap search of the hub size 10 presentation. -/
def c2e81 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .left])

theorem c2e81_ok :
    c2At c2e81.1.size theRedpart (theDruleFork c2e81.1.size).1
      (theDruleFork c2e81.1.size).2 c2e81 = true := by
  decide +kernel

/-- Cut subtree 82 of a hubcap search of the hub size 10 presentation. -/
def c2e82 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .left])

theorem c2e82_ok :
    c2At c2e82.1.size theRedpart (theDruleFork c2e82.1.size).1
      (theDruleFork c2e82.1.size).2 c2e82 = true := by
  decide +kernel

/-- Cut subtree 83 of a hubcap search of the hub size 10 presentation. -/
def c2e83 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .left])

theorem c2e83_ok :
    c2At c2e83.1.size theRedpart (theDruleFork c2e83.1.size).1
      (theDruleFork c2e83.1.size).2 c2e83 = true := by
  decide +kernel

/-- Cut subtree 84 of a hubcap search of the hub size 10 presentation. -/
def c2e84 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .left])

theorem c2e84_ok :
    c2At c2e84.1.size theRedpart (theDruleFork c2e84.1.size).1
      (theDruleFork c2e84.1.size).2 c2e84 = true := by
  decide +kernel

/-- Cut subtree 85 of a hubcap search of the hub size 10 presentation. -/
def c2e85 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .left])

theorem c2e85_ok :
    c2At c2e85.1.size theRedpart (theDruleFork c2e85.1.size).1
      (theDruleFork c2e85.1.size).2 c2e85 = true := by
  decide +kernel

/-- Cut subtree 86 of a hubcap search of the hub size 10 presentation. -/
def c2e86 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e86_ok :
    c2At c2e86.1.size theRedpart (theDruleFork c2e86.1.size).1
      (theDruleFork c2e86.1.size).2 c2e86 = true := by
  decide +kernel

/-- Cut subtree 87 of a hubcap search of the hub size 10 presentation. -/
def c2e87 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e87_ok :
    c2At c2e87.1.size theRedpart (theDruleFork c2e87.1.size).1
      (theDruleFork c2e87.1.size).2 c2e87 = true := by
  decide +kernel

/-- Cut subtree 88 of a hubcap search of the hub size 10 presentation. -/
def c2e88 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e88_ok :
    c2At c2e88.1.size theRedpart (theDruleFork c2e88.1.size).1
      (theDruleFork c2e88.1.size).2 c2e88 = true := by
  decide +kernel

/-- Cut subtree 89 of a hubcap search of the hub size 10 presentation. -/
def c2e89 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e89_ok :
    c2At c2e89.1.size theRedpart (theDruleFork c2e89.1.size).1
      (theDruleFork c2e89.1.size).2 c2e89 = true := by
  decide +kernel

/-- Cut subtree 90 of a hubcap search of the hub size 10 presentation. -/
def c2e90 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e90_ok :
    c2At c2e90.1.size theRedpart (theDruleFork c2e90.1.size).1
      (theDruleFork c2e90.1.size).2 c2e90 = true := by
  decide +kernel

/-- Cut subtree 91 of a hubcap search of the hub size 10 presentation. -/
def c2e91 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e91_ok :
    c2At c2e91.1.size theRedpart (theDruleFork c2e91.1.size).1
      (theDruleFork c2e91.1.size).2 c2e91 = true := by
  decide +kernel

/-- Cut subtree 92 of a hubcap search of the hub size 10 presentation. -/
def c2e92 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e92_ok :
    c2At c2e92.1.size theRedpart (theDruleFork c2e92.1.size).1
      (theDruleFork c2e92.1.size).2 c2e92 = true := by
  decide +kernel

/-- Cut subtree 93 of a hubcap search of the hub size 10 presentation. -/
def c2e93 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .left])

theorem c2e93_ok :
    c2At c2e93.1.size theRedpart (theDruleFork c2e93.1.size).1
      (theDruleFork c2e93.1.size).2 c2e93 = true := by
  decide +kernel

/-- Cut subtree 94 of a hubcap search of the hub size 10 presentation. -/
def c2e94 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e94_ok :
    c2At c2e94.1.size theRedpart (theDruleFork c2e94.1.size).1
      (theDruleFork c2e94.1.size).2 c2e94 = true := by
  decide +kernel

/-- Cut subtree 95 of a hubcap search of the hub size 10 presentation. -/
def c2e95 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e95_ok :
    c2At c2e95.1.size theRedpart (theDruleFork c2e95.1.size).1
      (theDruleFork c2e95.1.size).2 c2e95 = true := by
  decide +kernel

/-- Cut subtree 96 of a hubcap search of the hub size 10 presentation. -/
def c2e96 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e96_ok :
    c2At c2e96.1.size theRedpart (theDruleFork c2e96.1.size).1
      (theDruleFork c2e96.1.size).2 c2e96 = true := by
  decide +kernel

/-- Cut subtree 97 of a hubcap search of the hub size 10 presentation. -/
def c2e97 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e97_ok :
    c2At c2e97.1.size theRedpart (theDruleFork c2e97.1.size).1
      (theDruleFork c2e97.1.size).2 c2e97 = true := by
  decide +kernel

/-- Cut subtree 98 of a hubcap search of the hub size 10 presentation. -/
def c2e98 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e98_ok :
    c2At c2e98.1.size theRedpart (theDruleFork c2e98.1.size).1
      (theDruleFork c2e98.1.size).2 c2e98 = true := by
  decide +kernel

/-- Cut subtree 99 of a hubcap search of the hub size 10 presentation. -/
def c2e99 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e99_ok :
    c2At c2e99.1.size theRedpart (theDruleFork c2e99.1.size).1
      (theDruleFork c2e99.1.size).2 c2e99 = true := by
  decide +kernel

/-- Cut subtree 100 of a hubcap search of the hub size 10 presentation. -/
def c2e100 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e100_ok :
    c2At c2e100.1.size theRedpart (theDruleFork c2e100.1.size).1
      (theDruleFork c2e100.1.size).2 c2e100 = true := by
  decide +kernel

/-- Cut subtree 101 of a hubcap search of the hub size 10 presentation. -/
def c2e101 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e101_ok :
    c2At c2e101.1.size theRedpart (theDruleFork c2e101.1.size).1
      (theDruleFork c2e101.1.size).2 c2e101 = true := by
  decide +kernel

/-- Cut subtree 102 of a hubcap search of the hub size 10 presentation. -/
def c2e102 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr56 .pr59 (.cons .pr55 .pr59 (.cons .pr89 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right])

theorem c2e102_ok :
    c2At c2e102.1.size theRedpart (theDruleFork c2e102.1.size).1
      (theDruleFork c2e102.1.size).2 c2e102 = true := by
  decide +kernel

/-- The cut subtrees of part 1. -/
def cut1Entries : List (Part × ℕ × ℤ × List C2Dir) :=
  [c2e0, c2e1, c2e2, c2e3, c2e4, c2e5, c2e6, c2e7, c2e8, c2e9, c2e10, c2e11, c2e12, c2e13, c2e14,
    c2e15, c2e16, c2e17, c2e18, c2e19, c2e20, c2e21, c2e22, c2e23, c2e24, c2e25, c2e26, c2e27,
    c2e28, c2e29, c2e30, c2e31, c2e32, c2e33, c2e34, c2e35, c2e36, c2e37, c2e38, c2e39, c2e40,
    c2e41, c2e42, c2e43, c2e44, c2e45, c2e46, c2e47, c2e48, c2e49, c2e50, c2e51, c2e52, c2e53,
    c2e54, c2e55, c2e56, c2e57, c2e58, c2e59, c2e60, c2e61, c2e62, c2e63, c2e64, c2e65, c2e66,
    c2e67, c2e68, c2e69, c2e70, c2e71, c2e72, c2e73, c2e74, c2e75, c2e76, c2e77, c2e78, c2e79,
    c2e80, c2e81, c2e82, c2e83, c2e84, c2e85, c2e86, c2e87, c2e88, c2e89, c2e90, c2e91, c2e92,
    c2e93, c2e94, c2e95, c2e96, c2e97, c2e98, c2e99, c2e100, c2e101, c2e102]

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
  refine List.forall_mem_cons.2 ⟨c2e15_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e16_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e17_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e18_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e19_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e20_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e21_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e22_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e23_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e24_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e25_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e26_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e27_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e28_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e29_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e30_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e31_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e32_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e33_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e34_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e35_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e36_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e37_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e38_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e39_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e40_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e41_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e42_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e43_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e44_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e45_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e46_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e47_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e48_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e49_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e50_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e51_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e52_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e53_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e54_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e55_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e56_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e57_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e58_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e59_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e60_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e61_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e62_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e63_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e64_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e65_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e66_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e67_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e68_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e69_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e70_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e71_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e72_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e73_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e74_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e75_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e76_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e77_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e78_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e79_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e80_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e81_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e82_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e83_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e84_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e85_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e86_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e87_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e88_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e89_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e90_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e91_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e92_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e93_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e94_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e95_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e96_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e97_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e98_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e99_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e100_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e101_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e102_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present10
