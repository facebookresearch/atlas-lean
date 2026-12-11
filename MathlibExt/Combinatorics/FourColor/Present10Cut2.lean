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
# Presentation for hub size 10, hubcap search part 2

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present10.v`): subtrees of the discharging searches of heavy hubcaps of the presentation for
hub size 10, each checked by the kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present10

/-- Cut subtree 103 of a hubcap search of the hub size 10 presentation. -/
def c2e103 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.left])

theorem c2e103_ok :
    c2At c2e103.1.size theRedpart (theDruleFork c2e103.1.size).1
      (theDruleFork c2e103.1.size).2 c2e103 = true := by
  decide +kernel

/-- Cut subtree 104 of a hubcap search of the hub size 10 presentation. -/
def c2e104 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .left])

theorem c2e104_ok :
    c2At c2e104.1.size theRedpart (theDruleFork c2e104.1.size).1
      (theDruleFork c2e104.1.size).2 c2e104 = true := by
  decide +kernel

/-- Cut subtree 105 of a hubcap search of the hub size 10 presentation. -/
def c2e105 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .left])

theorem c2e105_ok :
    c2At c2e105.1.size theRedpart (theDruleFork c2e105.1.size).1
      (theDruleFork c2e105.1.size).2 c2e105 = true := by
  decide +kernel

/-- Cut subtree 106 of a hubcap search of the hub size 10 presentation. -/
def c2e106 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .left])

theorem c2e106_ok :
    c2At c2e106.1.size theRedpart (theDruleFork c2e106.1.size).1
      (theDruleFork c2e106.1.size).2 c2e106 = true := by
  decide +kernel

/-- Cut subtree 107 of a hubcap search of the hub size 10 presentation. -/
def c2e107 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .left])

theorem c2e107_ok :
    c2At c2e107.1.size theRedpart (theDruleFork c2e107.1.size).1
      (theDruleFork c2e107.1.size).2 c2e107 = true := by
  decide +kernel

/-- Cut subtree 108 of a hubcap search of the hub size 10 presentation. -/
def c2e108 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .left])

theorem c2e108_ok :
    c2At c2e108.1.size theRedpart (theDruleFork c2e108.1.size).1
      (theDruleFork c2e108.1.size).2 c2e108 = true := by
  decide +kernel

/-- Cut subtree 109 of a hubcap search of the hub size 10 presentation. -/
def c2e109 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e109_ok :
    c2At c2e109.1.size theRedpart (theDruleFork c2e109.1.size).1
      (theDruleFork c2e109.1.size).2 c2e109 = true := by
  decide +kernel

/-- Cut subtree 110 of a hubcap search of the hub size 10 presentation. -/
def c2e110 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e110_ok :
    c2At c2e110.1.size theRedpart (theDruleFork c2e110.1.size).1
      (theDruleFork c2e110.1.size).2 c2e110 = true := by
  decide +kernel

/-- Cut subtree 111 of a hubcap search of the hub size 10 presentation. -/
def c2e111 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e111_ok :
    c2At c2e111.1.size theRedpart (theDruleFork c2e111.1.size).1
      (theDruleFork c2e111.1.size).2 c2e111 = true := by
  decide +kernel

/-- Cut subtree 112 of a hubcap search of the hub size 10 presentation. -/
def c2e112 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e112_ok :
    c2At c2e112.1.size theRedpart (theDruleFork c2e112.1.size).1
      (theDruleFork c2e112.1.size).2 c2e112 = true := by
  decide +kernel

/-- Cut subtree 113 of a hubcap search of the hub size 10 presentation. -/
def c2e113 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e113_ok :
    c2At c2e113.1.size theRedpart (theDruleFork c2e113.1.size).1
      (theDruleFork c2e113.1.size).2 c2e113 = true := by
  decide +kernel

/-- Cut subtree 114 of a hubcap search of the hub size 10 presentation. -/
def c2e114 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e114_ok :
    c2At c2e114.1.size theRedpart (theDruleFork c2e114.1.size).1
      (theDruleFork c2e114.1.size).2 c2e114 = true := by
  decide +kernel

/-- Cut subtree 115 of a hubcap search of the hub size 10 presentation. -/
def c2e115 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e115_ok :
    c2At c2e115.1.size theRedpart (theDruleFork c2e115.1.size).1
      (theDruleFork c2e115.1.size).2 c2e115 = true := by
  decide +kernel

/-- Cut subtree 116 of a hubcap search of the hub size 10 presentation. -/
def c2e116 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .left])

theorem c2e116_ok :
    c2At c2e116.1.size theRedpart (theDruleFork c2e116.1.size).1
      (theDruleFork c2e116.1.size).2 c2e116 = true := by
  decide +kernel

/-- Cut subtree 117 of a hubcap search of the hub size 10 presentation. -/
def c2e117 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right])

theorem c2e117_ok :
    c2At c2e117.1.size theRedpart (theDruleFork c2e117.1.size).1
      (theDruleFork c2e117.1.size).2 c2e117 = true := by
  decide +kernel

/-- Cut subtree 118 of a hubcap search of the hub size 10 presentation. -/
def c2e118 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.left])

theorem c2e118_ok :
    c2At c2e118.1.size theRedpart (theDruleFork c2e118.1.size).1
      (theDruleFork c2e118.1.size).2 c2e118 = true := by
  decide +kernel

/-- Cut subtree 119 of a hubcap search of the hub size 10 presentation. -/
def c2e119 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .left])

theorem c2e119_ok :
    c2At c2e119.1.size theRedpart (theDruleFork c2e119.1.size).1
      (theDruleFork c2e119.1.size).2 c2e119 = true := by
  decide +kernel

/-- Cut subtree 120 of a hubcap search of the hub size 10 presentation. -/
def c2e120 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .left])

theorem c2e120_ok :
    c2At c2e120.1.size theRedpart (theDruleFork c2e120.1.size).1
      (theDruleFork c2e120.1.size).2 c2e120 = true := by
  decide +kernel

/-- Cut subtree 121 of a hubcap search of the hub size 10 presentation. -/
def c2e121 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .left])

theorem c2e121_ok :
    c2At c2e121.1.size theRedpart (theDruleFork c2e121.1.size).1
      (theDruleFork c2e121.1.size).2 c2e121 = true := by
  decide +kernel

/-- Cut subtree 122 of a hubcap search of the hub size 10 presentation. -/
def c2e122 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .left])

theorem c2e122_ok :
    c2At c2e122.1.size theRedpart (theDruleFork c2e122.1.size).1
      (theDruleFork c2e122.1.size).2 c2e122 = true := by
  decide +kernel

/-- Cut subtree 123 of a hubcap search of the hub size 10 presentation. -/
def c2e123 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .left])

theorem c2e123_ok :
    c2At c2e123.1.size theRedpart (theDruleFork c2e123.1.size).1
      (theDruleFork c2e123.1.size).2 c2e123 = true := by
  decide +kernel

/-- Cut subtree 124 of a hubcap search of the hub size 10 presentation. -/
def c2e124 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e124_ok :
    c2At c2e124.1.size theRedpart (theDruleFork c2e124.1.size).1
      (theDruleFork c2e124.1.size).2 c2e124 = true := by
  decide +kernel

/-- Cut subtree 125 of a hubcap search of the hub size 10 presentation. -/
def c2e125 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e125_ok :
    c2At c2e125.1.size theRedpart (theDruleFork c2e125.1.size).1
      (theDruleFork c2e125.1.size).2 c2e125 = true := by
  decide +kernel

/-- Cut subtree 126 of a hubcap search of the hub size 10 presentation. -/
def c2e126 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e126_ok :
    c2At c2e126.1.size theRedpart (theDruleFork c2e126.1.size).1
      (theDruleFork c2e126.1.size).2 c2e126 = true := by
  decide +kernel

/-- Cut subtree 127 of a hubcap search of the hub size 10 presentation. -/
def c2e127 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e127_ok :
    c2At c2e127.1.size theRedpart (theDruleFork c2e127.1.size).1
      (theDruleFork c2e127.1.size).2 c2e127 = true := by
  decide +kernel

/-- Cut subtree 128 of a hubcap search of the hub size 10 presentation. -/
def c2e128 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e128_ok :
    c2At c2e128.1.size theRedpart (theDruleFork c2e128.1.size).1
      (theDruleFork c2e128.1.size).2 c2e128 = true := by
  decide +kernel

/-- Cut subtree 129 of a hubcap search of the hub size 10 presentation. -/
def c2e129 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e129_ok :
    c2At c2e129.1.size theRedpart (theDruleFork c2e129.1.size).1
      (theDruleFork c2e129.1.size).2 c2e129 = true := by
  decide +kernel

/-- Cut subtree 130 of a hubcap search of the hub size 10 presentation. -/
def c2e130 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e130_ok :
    c2At c2e130.1.size theRedpart (theDruleFork c2e130.1.size).1
      (theDruleFork c2e130.1.size).2 c2e130 = true := by
  decide +kernel

/-- Cut subtree 131 of a hubcap search of the hub size 10 presentation. -/
def c2e131 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .left])

theorem c2e131_ok :
    c2At c2e131.1.size theRedpart (theDruleFork c2e131.1.size).1
      (theDruleFork c2e131.1.size).2 c2e131 = true := by
  decide +kernel

/-- Cut subtree 132 of a hubcap search of the hub size 10 presentation. -/
def c2e132 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e132_ok :
    c2At c2e132.1.size theRedpart (theDruleFork c2e132.1.size).1
      (theDruleFork c2e132.1.size).2 c2e132 = true := by
  decide +kernel

/-- Cut subtree 133 of a hubcap search of the hub size 10 presentation. -/
def c2e133 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e133_ok :
    c2At c2e133.1.size theRedpart (theDruleFork c2e133.1.size).1
      (theDruleFork c2e133.1.size).2 c2e133 = true := by
  decide +kernel

/-- Cut subtree 134 of a hubcap search of the hub size 10 presentation. -/
def c2e134 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e134_ok :
    c2At c2e134.1.size theRedpart (theDruleFork c2e134.1.size).1
      (theDruleFork c2e134.1.size).2 c2e134 = true := by
  decide +kernel

/-- Cut subtree 135 of a hubcap search of the hub size 10 presentation. -/
def c2e135 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e135_ok :
    c2At c2e135.1.size theRedpart (theDruleFork c2e135.1.size).1
      (theDruleFork c2e135.1.size).2 c2e135 = true := by
  decide +kernel

/-- Cut subtree 136 of a hubcap search of the hub size 10 presentation. -/
def c2e136 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e136_ok :
    c2At c2e136.1.size theRedpart (theDruleFork c2e136.1.size).1
      (theDruleFork c2e136.1.size).2 c2e136 = true := by
  decide +kernel

/-- Cut subtree 137 of a hubcap search of the hub size 10 presentation. -/
def c2e137 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e137_ok :
    c2At c2e137.1.size theRedpart (theDruleFork c2e137.1.size).1
      (theDruleFork c2e137.1.size).2 c2e137 = true := by
  decide +kernel

/-- Cut subtree 138 of a hubcap search of the hub size 10 presentation. -/
def c2e138 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e138_ok :
    c2At c2e138.1.size theRedpart (theDruleFork c2e138.1.size).1
      (theDruleFork c2e138.1.size).2 c2e138 = true := by
  decide +kernel

/-- Cut subtree 139 of a hubcap search of the hub size 10 presentation. -/
def c2e139 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e139_ok :
    c2At c2e139.1.size theRedpart (theDruleFork c2e139.1.size).1
      (theDruleFork c2e139.1.size).2 c2e139 = true := by
  decide +kernel

/-- Cut subtree 140 of a hubcap search of the hub size 10 presentation. -/
def c2e140 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e140_ok :
    c2At c2e140.1.size theRedpart (theDruleFork c2e140.1.size).1
      (theDruleFork c2e140.1.size).2 c2e140 = true := by
  decide +kernel

/-- Cut subtree 141 of a hubcap search of the hub size 10 presentation. -/
def c2e141 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    .nil)))))))))), 3, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right])

theorem c2e141_ok :
    c2At c2e141.1.size theRedpart (theDruleFork c2e141.1.size).1
      (theDruleFork c2e141.1.size).2 c2e141 = true := by
  decide +kernel

/-- Cut subtree 142 of a hubcap search of the hub size 10 presentation. -/
def c2e142 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.left])

theorem c2e142_ok :
    c2At c2e142.1.size theRedpart (theDruleFork c2e142.1.size).1
      (theDruleFork c2e142.1.size).2 c2e142 = true := by
  decide +kernel

/-- Cut subtree 143 of a hubcap search of the hub size 10 presentation. -/
def c2e143 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .left])

theorem c2e143_ok :
    c2At c2e143.1.size theRedpart (theDruleFork c2e143.1.size).1
      (theDruleFork c2e143.1.size).2 c2e143 = true := by
  decide +kernel

/-- Cut subtree 144 of a hubcap search of the hub size 10 presentation. -/
def c2e144 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .left])

theorem c2e144_ok :
    c2At c2e144.1.size theRedpart (theDruleFork c2e144.1.size).1
      (theDruleFork c2e144.1.size).2 c2e144 = true := by
  decide +kernel

/-- Cut subtree 145 of a hubcap search of the hub size 10 presentation. -/
def c2e145 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .left])

theorem c2e145_ok :
    c2At c2e145.1.size theRedpart (theDruleFork c2e145.1.size).1
      (theDruleFork c2e145.1.size).2 c2e145 = true := by
  decide +kernel

/-- Cut subtree 146 of a hubcap search of the hub size 10 presentation. -/
def c2e146 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .left])

theorem c2e146_ok :
    c2At c2e146.1.size theRedpart (theDruleFork c2e146.1.size).1
      (theDruleFork c2e146.1.size).2 c2e146 = true := by
  decide +kernel

/-- Cut subtree 147 of a hubcap search of the hub size 10 presentation. -/
def c2e147 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .left])

theorem c2e147_ok :
    c2At c2e147.1.size theRedpart (theDruleFork c2e147.1.size).1
      (theDruleFork c2e147.1.size).2 c2e147 = true := by
  decide +kernel

/-- Cut subtree 148 of a hubcap search of the hub size 10 presentation. -/
def c2e148 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e148_ok :
    c2At c2e148.1.size theRedpart (theDruleFork c2e148.1.size).1
      (theDruleFork c2e148.1.size).2 c2e148 = true := by
  decide +kernel

/-- Cut subtree 149 of a hubcap search of the hub size 10 presentation. -/
def c2e149 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e149_ok :
    c2At c2e149.1.size theRedpart (theDruleFork c2e149.1.size).1
      (theDruleFork c2e149.1.size).2 c2e149 = true := by
  decide +kernel

/-- Cut subtree 150 of a hubcap search of the hub size 10 presentation. -/
def c2e150 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e150_ok :
    c2At c2e150.1.size theRedpart (theDruleFork c2e150.1.size).1
      (theDruleFork c2e150.1.size).2 c2e150 = true := by
  decide +kernel

/-- Cut subtree 151 of a hubcap search of the hub size 10 presentation. -/
def c2e151 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e151_ok :
    c2At c2e151.1.size theRedpart (theDruleFork c2e151.1.size).1
      (theDruleFork c2e151.1.size).2 c2e151 = true := by
  decide +kernel

/-- Cut subtree 152 of a hubcap search of the hub size 10 presentation. -/
def c2e152 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e152_ok :
    c2At c2e152.1.size theRedpart (theDruleFork c2e152.1.size).1
      (theDruleFork c2e152.1.size).2 c2e152 = true := by
  decide +kernel

/-- Cut subtree 153 of a hubcap search of the hub size 10 presentation. -/
def c2e153 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e153_ok :
    c2At c2e153.1.size theRedpart (theDruleFork c2e153.1.size).1
      (theDruleFork c2e153.1.size).2 c2e153 = true := by
  decide +kernel

/-- Cut subtree 154 of a hubcap search of the hub size 10 presentation. -/
def c2e154 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right])

theorem c2e154_ok :
    c2At c2e154.1.size theRedpart (theDruleFork c2e154.1.size).1
      (theDruleFork c2e154.1.size).2 c2e154 = true := by
  decide +kernel

/-- Cut subtree 155 of a hubcap search of the hub size 10 presentation. -/
def c2e155 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.left])

theorem c2e155_ok :
    c2At c2e155.1.size theRedpart (theDruleFork c2e155.1.size).1
      (theDruleFork c2e155.1.size).2 c2e155 = true := by
  decide +kernel

/-- Cut subtree 156 of a hubcap search of the hub size 10 presentation. -/
def c2e156 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .left])

theorem c2e156_ok :
    c2At c2e156.1.size theRedpart (theDruleFork c2e156.1.size).1
      (theDruleFork c2e156.1.size).2 c2e156 = true := by
  decide +kernel

/-- Cut subtree 157 of a hubcap search of the hub size 10 presentation. -/
def c2e157 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .left])

theorem c2e157_ok :
    c2At c2e157.1.size theRedpart (theDruleFork c2e157.1.size).1
      (theDruleFork c2e157.1.size).2 c2e157 = true := by
  decide +kernel

/-- Cut subtree 158 of a hubcap search of the hub size 10 presentation. -/
def c2e158 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .left])

theorem c2e158_ok :
    c2At c2e158.1.size theRedpart (theDruleFork c2e158.1.size).1
      (theDruleFork c2e158.1.size).2 c2e158 = true := by
  decide +kernel

/-- Cut subtree 159 of a hubcap search of the hub size 10 presentation. -/
def c2e159 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .left])

theorem c2e159_ok :
    c2At c2e159.1.size theRedpart (theDruleFork c2e159.1.size).1
      (theDruleFork c2e159.1.size).2 c2e159 = true := by
  decide +kernel

/-- Cut subtree 160 of a hubcap search of the hub size 10 presentation. -/
def c2e160 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .left])

theorem c2e160_ok :
    c2At c2e160.1.size theRedpart (theDruleFork c2e160.1.size).1
      (theDruleFork c2e160.1.size).2 c2e160 = true := by
  decide +kernel

/-- Cut subtree 161 of a hubcap search of the hub size 10 presentation. -/
def c2e161 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e161_ok :
    c2At c2e161.1.size theRedpart (theDruleFork c2e161.1.size).1
      (theDruleFork c2e161.1.size).2 c2e161 = true := by
  decide +kernel

/-- Cut subtree 162 of a hubcap search of the hub size 10 presentation. -/
def c2e162 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e162_ok :
    c2At c2e162.1.size theRedpart (theDruleFork c2e162.1.size).1
      (theDruleFork c2e162.1.size).2 c2e162 = true := by
  decide +kernel

/-- Cut subtree 163 of a hubcap search of the hub size 10 presentation. -/
def c2e163 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e163_ok :
    c2At c2e163.1.size theRedpart (theDruleFork c2e163.1.size).1
      (theDruleFork c2e163.1.size).2 c2e163 = true := by
  decide +kernel

/-- Cut subtree 164 of a hubcap search of the hub size 10 presentation. -/
def c2e164 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e164_ok :
    c2At c2e164.1.size theRedpart (theDruleFork c2e164.1.size).1
      (theDruleFork c2e164.1.size).2 c2e164 = true := by
  decide +kernel

/-- Cut subtree 165 of a hubcap search of the hub size 10 presentation. -/
def c2e165 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e165_ok :
    c2At c2e165.1.size theRedpart (theDruleFork c2e165.1.size).1
      (theDruleFork c2e165.1.size).2 c2e165 = true := by
  decide +kernel

/-- Cut subtree 166 of a hubcap search of the hub size 10 presentation. -/
def c2e166 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e166_ok :
    c2At c2e166.1.size theRedpart (theDruleFork c2e166.1.size).1
      (theDruleFork c2e166.1.size).2 c2e166 = true := by
  decide +kernel

/-- Cut subtree 167 of a hubcap search of the hub size 10 presentation. -/
def c2e167 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e167_ok :
    c2At c2e167.1.size theRedpart (theDruleFork c2e167.1.size).1
      (theDruleFork c2e167.1.size).2 c2e167 = true := by
  decide +kernel

/-- Cut subtree 168 of a hubcap search of the hub size 10 presentation. -/
def c2e168 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .left])

theorem c2e168_ok :
    c2At c2e168.1.size theRedpart (theDruleFork c2e168.1.size).1
      (theDruleFork c2e168.1.size).2 c2e168 = true := by
  decide +kernel

/-- Cut subtree 169 of a hubcap search of the hub size 10 presentation. -/
def c2e169 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e169_ok :
    c2At c2e169.1.size theRedpart (theDruleFork c2e169.1.size).1
      (theDruleFork c2e169.1.size).2 c2e169 = true := by
  decide +kernel

/-- Cut subtree 170 of a hubcap search of the hub size 10 presentation. -/
def c2e170 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e170_ok :
    c2At c2e170.1.size theRedpart (theDruleFork c2e170.1.size).1
      (theDruleFork c2e170.1.size).2 c2e170 = true := by
  decide +kernel

/-- Cut subtree 171 of a hubcap search of the hub size 10 presentation. -/
def c2e171 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e171_ok :
    c2At c2e171.1.size theRedpart (theDruleFork c2e171.1.size).1
      (theDruleFork c2e171.1.size).2 c2e171 = true := by
  decide +kernel

/-- Cut subtree 172 of a hubcap search of the hub size 10 presentation. -/
def c2e172 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e172_ok :
    c2At c2e172.1.size theRedpart (theDruleFork c2e172.1.size).1
      (theDruleFork c2e172.1.size).2 c2e172 = true := by
  decide +kernel

/-- Cut subtree 173 of a hubcap search of the hub size 10 presentation. -/
def c2e173 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e173_ok :
    c2At c2e173.1.size theRedpart (theDruleFork c2e173.1.size).1
      (theDruleFork c2e173.1.size).2 c2e173 = true := by
  decide +kernel

/-- Cut subtree 174 of a hubcap search of the hub size 10 presentation. -/
def c2e174 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e174_ok :
    c2At c2e174.1.size theRedpart (theDruleFork c2e174.1.size).1
      (theDruleFork c2e174.1.size).2 c2e174 = true := by
  decide +kernel

/-- Cut subtree 175 of a hubcap search of the hub size 10 presentation. -/
def c2e175 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e175_ok :
    c2At c2e175.1.size theRedpart (theDruleFork c2e175.1.size).1
      (theDruleFork c2e175.1.size).2 c2e175 = true := by
  decide +kernel

/-- Cut subtree 176 of a hubcap search of the hub size 10 presentation. -/
def c2e176 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    .nil)))))))))), 2, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right])

theorem c2e176_ok :
    c2At c2e176.1.size theRedpart (theDruleFork c2e176.1.size).1
      (theDruleFork c2e176.1.size).2 c2e176 = true := by
  decide +kernel

/-- Cut subtree 177 of a hubcap search of the hub size 10 presentation. -/
def c2e177 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.left])

theorem c2e177_ok :
    c2At c2e177.1.size theRedpart (theDruleFork c2e177.1.size).1
      (theDruleFork c2e177.1.size).2 c2e177 = true := by
  decide +kernel

/-- Cut subtree 178 of a hubcap search of the hub size 10 presentation. -/
def c2e178 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .left])

theorem c2e178_ok :
    c2At c2e178.1.size theRedpart (theDruleFork c2e178.1.size).1
      (theDruleFork c2e178.1.size).2 c2e178 = true := by
  decide +kernel

/-- Cut subtree 179 of a hubcap search of the hub size 10 presentation. -/
def c2e179 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .left])

theorem c2e179_ok :
    c2At c2e179.1.size theRedpart (theDruleFork c2e179.1.size).1
      (theDruleFork c2e179.1.size).2 c2e179 = true := by
  decide +kernel

/-- Cut subtree 180 of a hubcap search of the hub size 10 presentation. -/
def c2e180 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .left])

theorem c2e180_ok :
    c2At c2e180.1.size theRedpart (theDruleFork c2e180.1.size).1
      (theDruleFork c2e180.1.size).2 c2e180 = true := by
  decide +kernel

/-- Cut subtree 181 of a hubcap search of the hub size 10 presentation. -/
def c2e181 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .left])

theorem c2e181_ok :
    c2At c2e181.1.size theRedpart (theDruleFork c2e181.1.size).1
      (theDruleFork c2e181.1.size).2 c2e181 = true := by
  decide +kernel

/-- Cut subtree 182 of a hubcap search of the hub size 10 presentation. -/
def c2e182 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .left])

theorem c2e182_ok :
    c2At c2e182.1.size theRedpart (theDruleFork c2e182.1.size).1
      (theDruleFork c2e182.1.size).2 c2e182 = true := by
  decide +kernel

/-- Cut subtree 183 of a hubcap search of the hub size 10 presentation. -/
def c2e183 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e183_ok :
    c2At c2e183.1.size theRedpart (theDruleFork c2e183.1.size).1
      (theDruleFork c2e183.1.size).2 c2e183 = true := by
  decide +kernel

/-- Cut subtree 184 of a hubcap search of the hub size 10 presentation. -/
def c2e184 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e184_ok :
    c2At c2e184.1.size theRedpart (theDruleFork c2e184.1.size).1
      (theDruleFork c2e184.1.size).2 c2e184 = true := by
  decide +kernel

/-- The cut subtrees of part 2. -/
def cut2Entries : List (Part × ℕ × ℤ × List C2Dir) :=
  [c2e103, c2e104, c2e105, c2e106, c2e107, c2e108, c2e109, c2e110, c2e111, c2e112, c2e113, c2e114,
    c2e115, c2e116, c2e117, c2e118, c2e119, c2e120, c2e121, c2e122, c2e123, c2e124, c2e125, c2e126,
    c2e127, c2e128, c2e129, c2e130, c2e131, c2e132, c2e133, c2e134, c2e135, c2e136, c2e137, c2e138,
    c2e139, c2e140, c2e141, c2e142, c2e143, c2e144, c2e145, c2e146, c2e147, c2e148, c2e149, c2e150,
    c2e151, c2e152, c2e153, c2e154, c2e155, c2e156, c2e157, c2e158, c2e159, c2e160, c2e161, c2e162,
    c2e163, c2e164, c2e165, c2e166, c2e167, c2e168, c2e169, c2e170, c2e171, c2e172, c2e173, c2e174,
    c2e175, c2e176, c2e177, c2e178, c2e179, c2e180, c2e181, c2e182, c2e183, c2e184]

theorem cut2Entries_ok : ∀ e ∈ cut2Entries,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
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
  refine List.forall_mem_cons.2 ⟨c2e158_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e159_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e160_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e161_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e162_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e163_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e164_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e165_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e166_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e167_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e168_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e169_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e170_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e171_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e172_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e173_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e174_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e175_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e176_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e177_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e178_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e179_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e180_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e181_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e182_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e183_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e184_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present10
