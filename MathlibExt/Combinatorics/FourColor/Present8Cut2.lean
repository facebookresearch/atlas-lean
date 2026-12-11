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

public import MathlibExt.Combinatorics.FourColor.PresentData

/-!
# Presentation for hub size 8, hubcap search part 2

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the discharging searches of heavy hubcaps of the presentation for
hub size 8, each checked by the kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Cut subtree 72 of a hubcap search of the hub size 8 presentation. -/
def c2e72 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr66 .pr59 (.cons .pr55 .pr79 (.cons .pr99 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right])

theorem c2e72_ok :
    c2At c2e72.1.size theRedpart (theDruleFork c2e72.1.size).1
      (theDruleFork c2e72.1.size).2 c2e72 = true := by
  decide +kernel

/-- Cut subtree 73 of a hubcap search of the hub size 8 presentation. -/
def c2e73 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.left])

theorem c2e73_ok :
    c2At c2e73.1.size theRedpart (theDruleFork c2e73.1.size).1
      (theDruleFork c2e73.1.size).2 c2e73 = true := by
  decide +kernel

/-- Cut subtree 74 of a hubcap search of the hub size 8 presentation. -/
def c2e74 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.right, .left])

theorem c2e74_ok :
    c2At c2e74.1.size theRedpart (theDruleFork c2e74.1.size).1
      (theDruleFork c2e74.1.size).2 c2e74 = true := by
  decide +kernel

/-- Cut subtree 75 of a hubcap search of the hub size 8 presentation. -/
def c2e75 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.right, .right,
    .left])

theorem c2e75_ok :
    c2At c2e75.1.size theRedpart (theDruleFork c2e75.1.size).1
      (theDruleFork c2e75.1.size).2 c2e75 = true := by
  decide +kernel

/-- Cut subtree 76 of a hubcap search of the hub size 8 presentation. -/
def c2e76 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.right, .right,
    .right, .left])

theorem c2e76_ok :
    c2At c2e76.1.size theRedpart (theDruleFork c2e76.1.size).1
      (theDruleFork c2e76.1.size).2 c2e76 = true := by
  decide +kernel

/-- Cut subtree 77 of a hubcap search of the hub size 8 presentation. -/
def c2e77 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.right, .right,
    .right, .right, .left])

theorem c2e77_ok :
    c2At c2e77.1.size theRedpart (theDruleFork c2e77.1.size).1
      (theDruleFork c2e77.1.size).2 c2e77 = true := by
  decide +kernel

/-- Cut subtree 78 of a hubcap search of the hub size 8 presentation. -/
def c2e78 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.right, .right,
    .right, .right, .right, .left])

theorem c2e78_ok :
    c2At c2e78.1.size theRedpart (theDruleFork c2e78.1.size).1
      (theDruleFork c2e78.1.size).2 c2e78 = true := by
  decide +kernel

/-- Cut subtree 79 of a hubcap search of the hub size 8 presentation. -/
def c2e79 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e79_ok :
    c2At c2e79.1.size theRedpart (theDruleFork c2e79.1.size).1
      (theDruleFork c2e79.1.size).2 c2e79 = true := by
  decide +kernel

/-- Cut subtree 80 of a hubcap search of the hub size 8 presentation. -/
def c2e80 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e80_ok :
    c2At c2e80.1.size theRedpart (theDruleFork c2e80.1.size).1
      (theDruleFork c2e80.1.size).2 c2e80 = true := by
  decide +kernel

/-- Cut subtree 81 of a hubcap search of the hub size 8 presentation. -/
def c2e81 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e81_ok :
    c2At c2e81.1.size theRedpart (theDruleFork c2e81.1.size).1
      (theDruleFork c2e81.1.size).2 c2e81 = true := by
  decide +kernel

/-- Cut subtree 82 of a hubcap search of the hub size 8 presentation. -/
def c2e82 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e82_ok :
    c2At c2e82.1.size theRedpart (theDruleFork c2e82.1.size).1
      (theDruleFork c2e82.1.size).2 c2e82 = true := by
  decide +kernel

/-- Cut subtree 83 of a hubcap search of the hub size 8 presentation. -/
def c2e83 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e83_ok :
    c2At c2e83.1.size theRedpart (theDruleFork c2e83.1.size).1
      (theDruleFork c2e83.1.size).2 c2e83 = true := by
  decide +kernel

/-- Cut subtree 84 of a hubcap search of the hub size 8 presentation. -/
def c2e84 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e84_ok :
    c2At c2e84.1.size theRedpart (theDruleFork c2e84.1.size).1
      (theDruleFork c2e84.1.size).2 c2e84 = true := by
  decide +kernel

/-- Cut subtree 85 of a hubcap search of the hub size 8 presentation. -/
def c2e85 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 7, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e85_ok :
    c2At c2e85.1.size theRedpart (theDruleFork c2e85.1.size).1
      (theDruleFork c2e85.1.size).2 c2e85 = true := by
  decide +kernel

/-- Cut subtree 86 of a hubcap search of the hub size 8 presentation. -/
def c2e86 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 3, 7, [.left])

theorem c2e86_ok :
    c2At c2e86.1.size theRedpart (theDruleFork c2e86.1.size).1
      (theDruleFork c2e86.1.size).2 c2e86 = true := by
  decide +kernel

/-- Cut subtree 87 of a hubcap search of the hub size 8 presentation. -/
def c2e87 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 3, 7, [.right, .left])

theorem c2e87_ok :
    c2At c2e87.1.size theRedpart (theDruleFork c2e87.1.size).1
      (theDruleFork c2e87.1.size).2 c2e87 = true := by
  decide +kernel

/-- Cut subtree 88 of a hubcap search of the hub size 8 presentation. -/
def c2e88 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 3, 7, [.right, .right,
    .left])

theorem c2e88_ok :
    c2At c2e88.1.size theRedpart (theDruleFork c2e88.1.size).1
      (theDruleFork c2e88.1.size).2 c2e88 = true := by
  decide +kernel

/-- Cut subtree 89 of a hubcap search of the hub size 8 presentation. -/
def c2e89 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 3, 7, [.right, .right,
    .right, .left])

theorem c2e89_ok :
    c2At c2e89.1.size theRedpart (theDruleFork c2e89.1.size).1
      (theDruleFork c2e89.1.size).2 c2e89 = true := by
  decide +kernel

/-- Cut subtree 90 of a hubcap search of the hub size 8 presentation. -/
def c2e90 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 3, 7, [.right, .right,
    .right, .right, .left])

theorem c2e90_ok :
    c2At c2e90.1.size theRedpart (theDruleFork c2e90.1.size).1
      (theDruleFork c2e90.1.size).2 c2e90 = true := by
  decide +kernel

/-- Cut subtree 91 of a hubcap search of the hub size 8 presentation. -/
def c2e91 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 3, 7, [.right, .right,
    .right, .right, .right, .left])

theorem c2e91_ok :
    c2At c2e91.1.size theRedpart (theDruleFork c2e91.1.size).1
      (theDruleFork c2e91.1.size).2 c2e91 = true := by
  decide +kernel

/-- Cut subtree 92 of a hubcap search of the hub size 8 presentation. -/
def c2e92 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 3, 7, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e92_ok :
    c2At c2e92.1.size theRedpart (theDruleFork c2e92.1.size).1
      (theDruleFork c2e92.1.size).2 c2e92 = true := by
  decide +kernel

/-- Cut subtree 93 of a hubcap search of the hub size 8 presentation. -/
def c2e93 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 3, 7, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e93_ok :
    c2At c2e93.1.size theRedpart (theDruleFork c2e93.1.size).1
      (theDruleFork c2e93.1.size).2 c2e93 = true := by
  decide +kernel

/-- Cut subtree 94 of a hubcap search of the hub size 8 presentation. -/
def c2e94 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 3, 7, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e94_ok :
    c2At c2e94.1.size theRedpart (theDruleFork c2e94.1.size).1
      (theDruleFork c2e94.1.size).2 c2e94 = true := by
  decide +kernel

/-- Cut subtree 95 of a hubcap search of the hub size 8 presentation. -/
def c2e95 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 3, 7, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e95_ok :
    c2At c2e95.1.size theRedpart (theDruleFork c2e95.1.size).1
      (theDruleFork c2e95.1.size).2 c2e95 = true := by
  decide +kernel

/-- Cut subtree 96 of a hubcap search of the hub size 8 presentation. -/
def c2e96 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 3, 7, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e96_ok :
    c2At c2e96.1.size theRedpart (theDruleFork c2e96.1.size).1
      (theDruleFork c2e96.1.size).2 c2e96 = true := by
  decide +kernel

/-- Cut subtree 97 of a hubcap search of the hub size 8 presentation. -/
def c2e97 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr69 .nil)))))))), 3, 7, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e97_ok :
    c2At c2e97.1.size theRedpart (theDruleFork c2e97.1.size).1
      (theDruleFork c2e97.1.size).2 c2e97 = true := by
  decide +kernel

/-- Cut subtree 98 of a hubcap search of the hub size 8 presentation. -/
def c2e98 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.left])

theorem c2e98_ok :
    c2At c2e98.1.size theRedpart (theDruleFork c2e98.1.size).1
      (theDruleFork c2e98.1.size).2 c2e98 = true := by
  decide +kernel

/-- Cut subtree 99 of a hubcap search of the hub size 8 presentation. -/
def c2e99 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .left])

theorem c2e99_ok :
    c2At c2e99.1.size theRedpart (theDruleFork c2e99.1.size).1
      (theDruleFork c2e99.1.size).2 c2e99 = true := by
  decide +kernel

/-- Cut subtree 100 of a hubcap search of the hub size 8 presentation. -/
def c2e100 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e100_ok :
    c2At c2e100.1.size theRedpart (theDruleFork c2e100.1.size).1
      (theDruleFork c2e100.1.size).2 c2e100 = true := by
  decide +kernel

/-- Cut subtree 101 of a hubcap search of the hub size 8 presentation. -/
def c2e101 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e101_ok :
    c2At c2e101.1.size theRedpart (theDruleFork c2e101.1.size).1
      (theDruleFork c2e101.1.size).2 c2e101 = true := by
  decide +kernel

/-- Cut subtree 102 of a hubcap search of the hub size 8 presentation. -/
def c2e102 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e102_ok :
    c2At c2e102.1.size theRedpart (theDruleFork c2e102.1.size).1
      (theDruleFork c2e102.1.size).2 c2e102 = true := by
  decide +kernel

/-- Cut subtree 103 of a hubcap search of the hub size 8 presentation. -/
def c2e103 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e103_ok :
    c2At c2e103.1.size theRedpart (theDruleFork c2e103.1.size).1
      (theDruleFork c2e103.1.size).2 c2e103 = true := by
  decide +kernel

/-- Cut subtree 104 of a hubcap search of the hub size 8 presentation. -/
def c2e104 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e104_ok :
    c2At c2e104.1.size theRedpart (theDruleFork c2e104.1.size).1
      (theDruleFork c2e104.1.size).2 c2e104 = true := by
  decide +kernel

/-- Cut subtree 105 of a hubcap search of the hub size 8 presentation. -/
def c2e105 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e105_ok :
    c2At c2e105.1.size theRedpart (theDruleFork c2e105.1.size).1
      (theDruleFork c2e105.1.size).2 c2e105 = true := by
  decide +kernel

/-- Cut subtree 106 of a hubcap search of the hub size 8 presentation. -/
def c2e106 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e106_ok :
    c2At c2e106.1.size theRedpart (theDruleFork c2e106.1.size).1
      (theDruleFork c2e106.1.size).2 c2e106 = true := by
  decide +kernel

/-- Cut subtree 107 of a hubcap search of the hub size 8 presentation. -/
def c2e107 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e107_ok :
    c2At c2e107.1.size theRedpart (theDruleFork c2e107.1.size).1
      (theDruleFork c2e107.1.size).2 c2e107 = true := by
  decide +kernel

/-- Cut subtree 108 of a hubcap search of the hub size 8 presentation. -/
def c2e108 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e108_ok :
    c2At c2e108.1.size theRedpart (theDruleFork c2e108.1.size).1
      (theDruleFork c2e108.1.size).2 c2e108 = true := by
  decide +kernel

/-- Cut subtree 109 of a hubcap search of the hub size 8 presentation. -/
def c2e109 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e109_ok :
    c2At c2e109.1.size theRedpart (theDruleFork c2e109.1.size).1
      (theDruleFork c2e109.1.size).2 c2e109 = true := by
  decide +kernel

/-- Cut subtree 110 of a hubcap search of the hub size 8 presentation. -/
def c2e110 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e110_ok :
    c2At c2e110.1.size theRedpart (theDruleFork c2e110.1.size).1
      (theDruleFork c2e110.1.size).2 c2e110 = true := by
  decide +kernel

/-- Cut subtree 111 of a hubcap search of the hub size 8 presentation. -/
def c2e111 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e111_ok :
    c2At c2e111.1.size theRedpart (theDruleFork c2e111.1.size).1
      (theDruleFork c2e111.1.size).2 c2e111 = true := by
  decide +kernel

/-- Cut subtree 112 of a hubcap search of the hub size 8 presentation. -/
def c2e112 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e112_ok :
    c2At c2e112.1.size theRedpart (theDruleFork c2e112.1.size).1
      (theDruleFork c2e112.1.size).2 c2e112 = true := by
  decide +kernel

/-- Cut subtree 113 of a hubcap search of the hub size 8 presentation. -/
def c2e113 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e113_ok :
    c2At c2e113.1.size theRedpart (theDruleFork c2e113.1.size).1
      (theDruleFork c2e113.1.size).2 c2e113 = true := by
  decide +kernel

/-- Cut subtree 114 of a hubcap search of the hub size 8 presentation. -/
def c2e114 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e114_ok :
    c2At c2e114.1.size theRedpart (theDruleFork c2e114.1.size).1
      (theDruleFork c2e114.1.size).2 c2e114 = true := by
  decide +kernel

/-- Cut subtree 115 of a hubcap search of the hub size 8 presentation. -/
def c2e115 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right])

theorem c2e115_ok :
    c2At c2e115.1.size theRedpart (theDruleFork c2e115.1.size).1
      (theDruleFork c2e115.1.size).2 c2e115 = true := by
  decide +kernel

/-- Cut subtree 116 of a hubcap search of the hub size 8 presentation. -/
def c2e116 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.left])

theorem c2e116_ok :
    c2At c2e116.1.size theRedpart (theDruleFork c2e116.1.size).1
      (theDruleFork c2e116.1.size).2 c2e116 = true := by
  decide +kernel

/-- Cut subtree 117 of a hubcap search of the hub size 8 presentation. -/
def c2e117 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .left])

theorem c2e117_ok :
    c2At c2e117.1.size theRedpart (theDruleFork c2e117.1.size).1
      (theDruleFork c2e117.1.size).2 c2e117 = true := by
  decide +kernel

/-- Cut subtree 118 of a hubcap search of the hub size 8 presentation. -/
def c2e118 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .left])

theorem c2e118_ok :
    c2At c2e118.1.size theRedpart (theDruleFork c2e118.1.size).1
      (theDruleFork c2e118.1.size).2 c2e118 = true := by
  decide +kernel

/-- Cut subtree 119 of a hubcap search of the hub size 8 presentation. -/
def c2e119 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .left])

theorem c2e119_ok :
    c2At c2e119.1.size theRedpart (theDruleFork c2e119.1.size).1
      (theDruleFork c2e119.1.size).2 c2e119 = true := by
  decide +kernel

/-- Cut subtree 120 of a hubcap search of the hub size 8 presentation. -/
def c2e120 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .left])

theorem c2e120_ok :
    c2At c2e120.1.size theRedpart (theDruleFork c2e120.1.size).1
      (theDruleFork c2e120.1.size).2 c2e120 = true := by
  decide +kernel

/-- Cut subtree 121 of a hubcap search of the hub size 8 presentation. -/
def c2e121 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .left])

theorem c2e121_ok :
    c2At c2e121.1.size theRedpart (theDruleFork c2e121.1.size).1
      (theDruleFork c2e121.1.size).2 c2e121 = true := by
  decide +kernel

/-- Cut subtree 122 of a hubcap search of the hub size 8 presentation. -/
def c2e122 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e122_ok :
    c2At c2e122.1.size theRedpart (theDruleFork c2e122.1.size).1
      (theDruleFork c2e122.1.size).2 c2e122 = true := by
  decide +kernel

/-- Cut subtree 123 of a hubcap search of the hub size 8 presentation. -/
def c2e123 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e123_ok :
    c2At c2e123.1.size theRedpart (theDruleFork c2e123.1.size).1
      (theDruleFork c2e123.1.size).2 c2e123 = true := by
  decide +kernel

/-- Cut subtree 124 of a hubcap search of the hub size 8 presentation. -/
def c2e124 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e124_ok :
    c2At c2e124.1.size theRedpart (theDruleFork c2e124.1.size).1
      (theDruleFork c2e124.1.size).2 c2e124 = true := by
  decide +kernel

/-- Cut subtree 125 of a hubcap search of the hub size 8 presentation. -/
def c2e125 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e125_ok :
    c2At c2e125.1.size theRedpart (theDruleFork c2e125.1.size).1
      (theDruleFork c2e125.1.size).2 c2e125 = true := by
  decide +kernel

/-- Cut subtree 126 of a hubcap search of the hub size 8 presentation. -/
def c2e126 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e126_ok :
    c2At c2e126.1.size theRedpart (theDruleFork c2e126.1.size).1
      (theDruleFork c2e126.1.size).2 c2e126 = true := by
  decide +kernel

/-- Cut subtree 127 of a hubcap search of the hub size 8 presentation. -/
def c2e127 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e127_ok :
    c2At c2e127.1.size theRedpart (theDruleFork c2e127.1.size).1
      (theDruleFork c2e127.1.size).2 c2e127 = true := by
  decide +kernel

/-- Cut subtree 128 of a hubcap search of the hub size 8 presentation. -/
def c2e128 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e128_ok :
    c2At c2e128.1.size theRedpart (theDruleFork c2e128.1.size).1
      (theDruleFork c2e128.1.size).2 c2e128 = true := by
  decide +kernel

/-- Cut subtree 129 of a hubcap search of the hub size 8 presentation. -/
def c2e129 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e129_ok :
    c2At c2e129.1.size theRedpart (theDruleFork c2e129.1.size).1
      (theDruleFork c2e129.1.size).2 c2e129 = true := by
  decide +kernel

/-- Cut subtree 130 of a hubcap search of the hub size 8 presentation. -/
def c2e130 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e130_ok :
    c2At c2e130.1.size theRedpart (theDruleFork c2e130.1.size).1
      (theDruleFork c2e130.1.size).2 c2e130 = true := by
  decide +kernel

/-- Cut subtree 131 of a hubcap search of the hub size 8 presentation. -/
def c2e131 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e131_ok :
    c2At c2e131.1.size theRedpart (theDruleFork c2e131.1.size).1
      (theDruleFork c2e131.1.size).2 c2e131 = true := by
  decide +kernel

/-- Cut subtree 132 of a hubcap search of the hub size 8 presentation. -/
def c2e132 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e132_ok :
    c2At c2e132.1.size theRedpart (theDruleFork c2e132.1.size).1
      (theDruleFork c2e132.1.size).2 c2e132 = true := by
  decide +kernel

/-- Cut subtree 133 of a hubcap search of the hub size 8 presentation. -/
def c2e133 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil)))))))), 4, 9, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right])

theorem c2e133_ok :
    c2At c2e133.1.size theRedpart (theDruleFork c2e133.1.size).1
      (theDruleFork c2e133.1.size).2 c2e133 = true := by
  decide +kernel

/-- Cut subtree 134 of a hubcap search of the hub size 8 presentation. -/
def c2e134 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.left])

theorem c2e134_ok :
    c2At c2e134.1.size theRedpart (theDruleFork c2e134.1.size).1
      (theDruleFork c2e134.1.size).2 c2e134 = true := by
  decide +kernel

/-- Cut subtree 135 of a hubcap search of the hub size 8 presentation. -/
def c2e135 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .left])

theorem c2e135_ok :
    c2At c2e135.1.size theRedpart (theDruleFork c2e135.1.size).1
      (theDruleFork c2e135.1.size).2 c2e135 = true := by
  decide +kernel

/-- Cut subtree 136 of a hubcap search of the hub size 8 presentation. -/
def c2e136 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e136_ok :
    c2At c2e136.1.size theRedpart (theDruleFork c2e136.1.size).1
      (theDruleFork c2e136.1.size).2 c2e136 = true := by
  decide +kernel

/-- Cut subtree 137 of a hubcap search of the hub size 8 presentation. -/
def c2e137 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e137_ok :
    c2At c2e137.1.size theRedpart (theDruleFork c2e137.1.size).1
      (theDruleFork c2e137.1.size).2 c2e137 = true := by
  decide +kernel

/-- Cut subtree 138 of a hubcap search of the hub size 8 presentation. -/
def c2e138 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e138_ok :
    c2At c2e138.1.size theRedpart (theDruleFork c2e138.1.size).1
      (theDruleFork c2e138.1.size).2 c2e138 = true := by
  decide +kernel

/-- Cut subtree 139 of a hubcap search of the hub size 8 presentation. -/
def c2e139 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e139_ok :
    c2At c2e139.1.size theRedpart (theDruleFork c2e139.1.size).1
      (theDruleFork c2e139.1.size).2 c2e139 = true := by
  decide +kernel

/-- Cut subtree 140 of a hubcap search of the hub size 8 presentation. -/
def c2e140 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e140_ok :
    c2At c2e140.1.size theRedpart (theDruleFork c2e140.1.size).1
      (theDruleFork c2e140.1.size).2 c2e140 = true := by
  decide +kernel

/-- Cut subtree 141 of a hubcap search of the hub size 8 presentation. -/
def c2e141 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e141_ok :
    c2At c2e141.1.size theRedpart (theDruleFork c2e141.1.size).1
      (theDruleFork c2e141.1.size).2 c2e141 = true := by
  decide +kernel

/-- Cut subtree 142 of a hubcap search of the hub size 8 presentation. -/
def c2e142 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e142_ok :
    c2At c2e142.1.size theRedpart (theDruleFork c2e142.1.size).1
      (theDruleFork c2e142.1.size).2 c2e142 = true := by
  decide +kernel

/-- Cut subtree 143 of a hubcap search of the hub size 8 presentation. -/
def c2e143 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e143_ok :
    c2At c2e143.1.size theRedpart (theDruleFork c2e143.1.size).1
      (theDruleFork c2e143.1.size).2 c2e143 = true := by
  decide +kernel

/-- Cut subtree 144 of a hubcap search of the hub size 8 presentation. -/
def c2e144 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e144_ok :
    c2At c2e144.1.size theRedpart (theDruleFork c2e144.1.size).1
      (theDruleFork c2e144.1.size).2 c2e144 = true := by
  decide +kernel

/-- Cut subtree 145 of a hubcap search of the hub size 8 presentation. -/
def c2e145 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e145_ok :
    c2At c2e145.1.size theRedpart (theDruleFork c2e145.1.size).1
      (theDruleFork c2e145.1.size).2 c2e145 = true := by
  decide +kernel

/-- Cut subtree 146 of a hubcap search of the hub size 8 presentation. -/
def c2e146 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e146_ok :
    c2At c2e146.1.size theRedpart (theDruleFork c2e146.1.size).1
      (theDruleFork c2e146.1.size).2 c2e146 = true := by
  decide +kernel

/-- Cut subtree 147 of a hubcap search of the hub size 8 presentation. -/
def c2e147 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e147_ok :
    c2At c2e147.1.size theRedpart (theDruleFork c2e147.1.size).1
      (theDruleFork c2e147.1.size).2 c2e147 = true := by
  decide +kernel

/-- Cut subtree 148 of a hubcap search of the hub size 8 presentation. -/
def c2e148 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e148_ok :
    c2At c2e148.1.size theRedpart (theDruleFork c2e148.1.size).1
      (theDruleFork c2e148.1.size).2 c2e148 = true := by
  decide +kernel

/-- Cut subtree 149 of a hubcap search of the hub size 8 presentation. -/
def c2e149 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e149_ok :
    c2At c2e149.1.size theRedpart (theDruleFork c2e149.1.size).1
      (theDruleFork c2e149.1.size).2 c2e149 = true := by
  decide +kernel

/-- Cut subtree 150 of a hubcap search of the hub size 8 presentation. -/
def c2e150 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e150_ok :
    c2At c2e150.1.size theRedpart (theDruleFork c2e150.1.size).1
      (theDruleFork c2e150.1.size).2 c2e150 = true := by
  decide +kernel

/-- Cut subtree 151 of a hubcap search of the hub size 8 presentation. -/
def c2e151 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right])

theorem c2e151_ok :
    c2At c2e151.1.size theRedpart (theDruleFork c2e151.1.size).1
      (theDruleFork c2e151.1.size).2 c2e151 = true := by
  decide +kernel

/-- Cut subtree 152 of a hubcap search of the hub size 8 presentation. -/
def c2e152 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.left])

theorem c2e152_ok :
    c2At c2e152.1.size theRedpart (theDruleFork c2e152.1.size).1
      (theDruleFork c2e152.1.size).2 c2e152 = true := by
  decide +kernel

/-- Cut subtree 153 of a hubcap search of the hub size 8 presentation. -/
def c2e153 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .left])

theorem c2e153_ok :
    c2At c2e153.1.size theRedpart (theDruleFork c2e153.1.size).1
      (theDruleFork c2e153.1.size).2 c2e153 = true := by
  decide +kernel

/-- Cut subtree 154 of a hubcap search of the hub size 8 presentation. -/
def c2e154 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e154_ok :
    c2At c2e154.1.size theRedpart (theDruleFork c2e154.1.size).1
      (theDruleFork c2e154.1.size).2 c2e154 = true := by
  decide +kernel

/-- Cut subtree 155 of a hubcap search of the hub size 8 presentation. -/
def c2e155 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e155_ok :
    c2At c2e155.1.size theRedpart (theDruleFork c2e155.1.size).1
      (theDruleFork c2e155.1.size).2 c2e155 = true := by
  decide +kernel

/-- Cut subtree 156 of a hubcap search of the hub size 8 presentation. -/
def c2e156 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e156_ok :
    c2At c2e156.1.size theRedpart (theDruleFork c2e156.1.size).1
      (theDruleFork c2e156.1.size).2 c2e156 = true := by
  decide +kernel

/-- Cut subtree 157 of a hubcap search of the hub size 8 presentation. -/
def c2e157 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e157_ok :
    c2At c2e157.1.size theRedpart (theDruleFork c2e157.1.size).1
      (theDruleFork c2e157.1.size).2 c2e157 = true := by
  decide +kernel

/-- The cut subtrees of part 2. -/
def cut2Entries : List (Part × ℕ × ℤ × List C2Dir) :=
  [c2e72, c2e73, c2e74, c2e75, c2e76, c2e77, c2e78, c2e79, c2e80, c2e81, c2e82, c2e83, c2e84,
    c2e85, c2e86, c2e87, c2e88, c2e89, c2e90, c2e91, c2e92, c2e93, c2e94, c2e95, c2e96, c2e97,
    c2e98, c2e99, c2e100, c2e101, c2e102, c2e103, c2e104, c2e105, c2e106, c2e107, c2e108, c2e109,
    c2e110, c2e111, c2e112, c2e113, c2e114, c2e115, c2e116, c2e117, c2e118, c2e119, c2e120, c2e121,
    c2e122, c2e123, c2e124, c2e125, c2e126, c2e127, c2e128, c2e129, c2e130, c2e131, c2e132, c2e133,
    c2e134, c2e135, c2e136, c2e137, c2e138, c2e139, c2e140, c2e141, c2e142, c2e143, c2e144, c2e145,
    c2e146, c2e147, c2e148, c2e149, c2e150, c2e151, c2e152, c2e153, c2e154, c2e155, c2e156, c2e157]

theorem cut2Entries_ok : ∀ e ∈ cut2Entries,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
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
  refine List.forall_mem_cons.2 ⟨c2e103_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e104_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e105_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e106_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e107_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e108_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e109_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e110_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e111_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e112_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e113_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e114_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e115_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e116_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e117_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e118_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e119_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e120_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e121_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e122_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e123_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e124_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e125_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e126_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e127_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e128_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e129_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e130_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e131_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e132_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e133_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e134_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e135_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e136_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e137_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e138_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e139_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e140_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e141_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e142_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e143_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e144_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e145_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e146_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e147_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e148_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e149_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e150_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e151_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e152_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e153_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e154_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e155_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e156_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e157_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
