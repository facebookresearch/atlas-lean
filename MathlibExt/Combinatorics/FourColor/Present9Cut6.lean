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

public import MathlibExt.Combinatorics.FourColor.PresentData

/-!
# Presentation for hub size 9, hubcap search part 6

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): subtrees of the discharging searches of heavy hubcaps of the presentation for
hub size 9, each checked by the kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Cut subtree 389 of a hubcap search of the hub size 9 presentation. -/
def c2e389 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .left])

theorem c2e389_ok :
    c2At c2e389.1.size theRedpart (theDruleFork c2e389.1.size).1
      (theDruleFork c2e389.1.size).2 c2e389 = true := by
  decide +kernel

/-- Cut subtree 390 of a hubcap search of the hub size 9 presentation. -/
def c2e390 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e390_ok :
    c2At c2e390.1.size theRedpart (theDruleFork c2e390.1.size).1
      (theDruleFork c2e390.1.size).2 c2e390 = true := by
  decide +kernel

/-- Cut subtree 391 of a hubcap search of the hub size 9 presentation. -/
def c2e391 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e391_ok :
    c2At c2e391.1.size theRedpart (theDruleFork c2e391.1.size).1
      (theDruleFork c2e391.1.size).2 c2e391 = true := by
  decide +kernel

/-- Cut subtree 392 of a hubcap search of the hub size 9 presentation. -/
def c2e392 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e392_ok :
    c2At c2e392.1.size theRedpart (theDruleFork c2e392.1.size).1
      (theDruleFork c2e392.1.size).2 c2e392 = true := by
  decide +kernel

/-- Cut subtree 393 of a hubcap search of the hub size 9 presentation. -/
def c2e393 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e393_ok :
    c2At c2e393.1.size theRedpart (theDruleFork c2e393.1.size).1
      (theDruleFork c2e393.1.size).2 c2e393 = true := by
  decide +kernel

/-- Cut subtree 394 of a hubcap search of the hub size 9 presentation. -/
def c2e394 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e394_ok :
    c2At c2e394.1.size theRedpart (theDruleFork c2e394.1.size).1
      (theDruleFork c2e394.1.size).2 c2e394 = true := by
  decide +kernel

/-- Cut subtree 395 of a hubcap search of the hub size 9 presentation. -/
def c2e395 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e395_ok :
    c2At c2e395.1.size theRedpart (theDruleFork c2e395.1.size).1
      (theDruleFork c2e395.1.size).2 c2e395 = true := by
  decide +kernel

/-- Cut subtree 396 of a hubcap search of the hub size 9 presentation. -/
def c2e396 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e396_ok :
    c2At c2e396.1.size theRedpart (theDruleFork c2e396.1.size).1
      (theDruleFork c2e396.1.size).2 c2e396 = true := by
  decide +kernel

/-- Cut subtree 397 of a hubcap search of the hub size 9 presentation. -/
def c2e397 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e397_ok :
    c2At c2e397.1.size theRedpart (theDruleFork c2e397.1.size).1
      (theDruleFork c2e397.1.size).2 c2e397 = true := by
  decide +kernel

/-- Cut subtree 398 of a hubcap search of the hub size 9 presentation. -/
def c2e398 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e398_ok :
    c2At c2e398.1.size theRedpart (theDruleFork c2e398.1.size).1
      (theDruleFork c2e398.1.size).2 c2e398 = true := by
  decide +kernel

/-- Cut subtree 399 of a hubcap search of the hub size 9 presentation. -/
def c2e399 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e399_ok :
    c2At c2e399.1.size theRedpart (theDruleFork c2e399.1.size).1
      (theDruleFork c2e399.1.size).2 c2e399 = true := by
  decide +kernel

/-- Cut subtree 400 of a hubcap search of the hub size 9 presentation. -/
def c2e400 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right])

theorem c2e400_ok :
    c2At c2e400.1.size theRedpart (theDruleFork c2e400.1.size).1
      (theDruleFork c2e400.1.size).2 c2e400 = true := by
  decide +kernel

/-- Cut subtree 401 of a hubcap search of the hub size 9 presentation. -/
def c2e401 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.left])

theorem c2e401_ok :
    c2At c2e401.1.size theRedpart (theDruleFork c2e401.1.size).1
      (theDruleFork c2e401.1.size).2 c2e401 = true := by
  decide +kernel

/-- Cut subtree 402 of a hubcap search of the hub size 9 presentation. -/
def c2e402 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .left])

theorem c2e402_ok :
    c2At c2e402.1.size theRedpart (theDruleFork c2e402.1.size).1
      (theDruleFork c2e402.1.size).2 c2e402 = true := by
  decide +kernel

/-- Cut subtree 403 of a hubcap search of the hub size 9 presentation. -/
def c2e403 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .left])

theorem c2e403_ok :
    c2At c2e403.1.size theRedpart (theDruleFork c2e403.1.size).1
      (theDruleFork c2e403.1.size).2 c2e403 = true := by
  decide +kernel

/-- Cut subtree 404 of a hubcap search of the hub size 9 presentation. -/
def c2e404 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .left])

theorem c2e404_ok :
    c2At c2e404.1.size theRedpart (theDruleFork c2e404.1.size).1
      (theDruleFork c2e404.1.size).2 c2e404 = true := by
  decide +kernel

/-- Cut subtree 405 of a hubcap search of the hub size 9 presentation. -/
def c2e405 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .left])

theorem c2e405_ok :
    c2At c2e405.1.size theRedpart (theDruleFork c2e405.1.size).1
      (theDruleFork c2e405.1.size).2 c2e405 = true := by
  decide +kernel

/-- Cut subtree 406 of a hubcap search of the hub size 9 presentation. -/
def c2e406 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e406_ok :
    c2At c2e406.1.size theRedpart (theDruleFork c2e406.1.size).1
      (theDruleFork c2e406.1.size).2 c2e406 = true := by
  decide +kernel

/-- Cut subtree 407 of a hubcap search of the hub size 9 presentation. -/
def c2e407 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e407_ok :
    c2At c2e407.1.size theRedpart (theDruleFork c2e407.1.size).1
      (theDruleFork c2e407.1.size).2 c2e407 = true := by
  decide +kernel

/-- Cut subtree 408 of a hubcap search of the hub size 9 presentation. -/
def c2e408 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e408_ok :
    c2At c2e408.1.size theRedpart (theDruleFork c2e408.1.size).1
      (theDruleFork c2e408.1.size).2 c2e408 = true := by
  decide +kernel

/-- Cut subtree 409 of a hubcap search of the hub size 9 presentation. -/
def c2e409 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e409_ok :
    c2At c2e409.1.size theRedpart (theDruleFork c2e409.1.size).1
      (theDruleFork c2e409.1.size).2 c2e409 = true := by
  decide +kernel

/-- Cut subtree 410 of a hubcap search of the hub size 9 presentation. -/
def c2e410 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e410_ok :
    c2At c2e410.1.size theRedpart (theDruleFork c2e410.1.size).1
      (theDruleFork c2e410.1.size).2 c2e410 = true := by
  decide +kernel

/-- Cut subtree 411 of a hubcap search of the hub size 9 presentation. -/
def c2e411 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e411_ok :
    c2At c2e411.1.size theRedpart (theDruleFork c2e411.1.size).1
      (theDruleFork c2e411.1.size).2 c2e411 = true := by
  decide +kernel

/-- Cut subtree 412 of a hubcap search of the hub size 9 presentation. -/
def c2e412 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e412_ok :
    c2At c2e412.1.size theRedpart (theDruleFork c2e412.1.size).1
      (theDruleFork c2e412.1.size).2 c2e412 = true := by
  decide +kernel

/-- Cut subtree 413 of a hubcap search of the hub size 9 presentation. -/
def c2e413 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e413_ok :
    c2At c2e413.1.size theRedpart (theDruleFork c2e413.1.size).1
      (theDruleFork c2e413.1.size).2 c2e413 = true := by
  decide +kernel

/-- Cut subtree 414 of a hubcap search of the hub size 9 presentation. -/
def c2e414 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e414_ok :
    c2At c2e414.1.size theRedpart (theDruleFork c2e414.1.size).1
      (theDruleFork c2e414.1.size).2 c2e414 = true := by
  decide +kernel

/-- Cut subtree 415 of a hubcap search of the hub size 9 presentation. -/
def c2e415 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e415_ok :
    c2At c2e415.1.size theRedpart (theDruleFork c2e415.1.size).1
      (theDruleFork c2e415.1.size).2 c2e415 = true := by
  decide +kernel

/-- Cut subtree 416 of a hubcap search of the hub size 9 presentation. -/
def c2e416 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59
    (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right])

theorem c2e416_ok :
    c2At c2e416.1.size theRedpart (theDruleFork c2e416.1.size).1
      (theDruleFork c2e416.1.size).2 c2e416 = true := by
  decide +kernel

/-- Cut subtree 417 of a hubcap search of the hub size 9 presentation. -/
def c2e417 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.left])

theorem c2e417_ok :
    c2At c2e417.1.size theRedpart (theDruleFork c2e417.1.size).1
      (theDruleFork c2e417.1.size).2 c2e417 = true := by
  decide +kernel

/-- Cut subtree 418 of a hubcap search of the hub size 9 presentation. -/
def c2e418 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .left])

theorem c2e418_ok :
    c2At c2e418.1.size theRedpart (theDruleFork c2e418.1.size).1
      (theDruleFork c2e418.1.size).2 c2e418 = true := by
  decide +kernel

/-- Cut subtree 419 of a hubcap search of the hub size 9 presentation. -/
def c2e419 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .left])

theorem c2e419_ok :
    c2At c2e419.1.size theRedpart (theDruleFork c2e419.1.size).1
      (theDruleFork c2e419.1.size).2 c2e419 = true := by
  decide +kernel

/-- Cut subtree 420 of a hubcap search of the hub size 9 presentation. -/
def c2e420 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .left])

theorem c2e420_ok :
    c2At c2e420.1.size theRedpart (theDruleFork c2e420.1.size).1
      (theDruleFork c2e420.1.size).2 c2e420 = true := by
  decide +kernel

/-- Cut subtree 421 of a hubcap search of the hub size 9 presentation. -/
def c2e421 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .left])

theorem c2e421_ok :
    c2At c2e421.1.size theRedpart (theDruleFork c2e421.1.size).1
      (theDruleFork c2e421.1.size).2 c2e421 = true := by
  decide +kernel

/-- Cut subtree 422 of a hubcap search of the hub size 9 presentation. -/
def c2e422 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e422_ok :
    c2At c2e422.1.size theRedpart (theDruleFork c2e422.1.size).1
      (theDruleFork c2e422.1.size).2 c2e422 = true := by
  decide +kernel

/-- Cut subtree 423 of a hubcap search of the hub size 9 presentation. -/
def c2e423 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e423_ok :
    c2At c2e423.1.size theRedpart (theDruleFork c2e423.1.size).1
      (theDruleFork c2e423.1.size).2 c2e423 = true := by
  decide +kernel

/-- Cut subtree 424 of a hubcap search of the hub size 9 presentation. -/
def c2e424 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e424_ok :
    c2At c2e424.1.size theRedpart (theDruleFork c2e424.1.size).1
      (theDruleFork c2e424.1.size).2 c2e424 = true := by
  decide +kernel

/-- Cut subtree 425 of a hubcap search of the hub size 9 presentation. -/
def c2e425 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e425_ok :
    c2At c2e425.1.size theRedpart (theDruleFork c2e425.1.size).1
      (theDruleFork c2e425.1.size).2 c2e425 = true := by
  decide +kernel

/-- Cut subtree 426 of a hubcap search of the hub size 9 presentation. -/
def c2e426 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e426_ok :
    c2At c2e426.1.size theRedpart (theDruleFork c2e426.1.size).1
      (theDruleFork c2e426.1.size).2 c2e426 = true := by
  decide +kernel

/-- Cut subtree 427 of a hubcap search of the hub size 9 presentation. -/
def c2e427 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e427_ok :
    c2At c2e427.1.size theRedpart (theDruleFork c2e427.1.size).1
      (theDruleFork c2e427.1.size).2 c2e427 = true := by
  decide +kernel

/-- Cut subtree 428 of a hubcap search of the hub size 9 presentation. -/
def c2e428 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e428_ok :
    c2At c2e428.1.size theRedpart (theDruleFork c2e428.1.size).1
      (theDruleFork c2e428.1.size).2 c2e428 = true := by
  decide +kernel

/-- Cut subtree 429 of a hubcap search of the hub size 9 presentation. -/
def c2e429 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e429_ok :
    c2At c2e429.1.size theRedpart (theDruleFork c2e429.1.size).1
      (theDruleFork c2e429.1.size).2 c2e429 = true := by
  decide +kernel

/-- Cut subtree 430 of a hubcap search of the hub size 9 presentation. -/
def c2e430 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e430_ok :
    c2At c2e430.1.size theRedpart (theDruleFork c2e430.1.size).1
      (theDruleFork c2e430.1.size).2 c2e430 = true := by
  decide +kernel

/-- Cut subtree 431 of a hubcap search of the hub size 9 presentation. -/
def c2e431 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e431_ok :
    c2At c2e431.1.size theRedpart (theDruleFork c2e431.1.size).1
      (theDruleFork c2e431.1.size).2 c2e431 = true := by
  decide +kernel

/-- Cut subtree 432 of a hubcap search of the hub size 9 presentation. -/
def c2e432 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr79 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right])

theorem c2e432_ok :
    c2At c2e432.1.size theRedpart (theDruleFork c2e432.1.size).1
      (theDruleFork c2e432.1.size).2 c2e432 = true := by
  decide +kernel

/-- Cut subtree 433 of a hubcap search of the hub size 9 presentation. -/
def c2e433 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.left])

theorem c2e433_ok :
    c2At c2e433.1.size theRedpart (theDruleFork c2e433.1.size).1
      (theDruleFork c2e433.1.size).2 c2e433 = true := by
  decide +kernel

/-- Cut subtree 434 of a hubcap search of the hub size 9 presentation. -/
def c2e434 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .left])

theorem c2e434_ok :
    c2At c2e434.1.size theRedpart (theDruleFork c2e434.1.size).1
      (theDruleFork c2e434.1.size).2 c2e434 = true := by
  decide +kernel

/-- Cut subtree 435 of a hubcap search of the hub size 9 presentation. -/
def c2e435 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .left])

theorem c2e435_ok :
    c2At c2e435.1.size theRedpart (theDruleFork c2e435.1.size).1
      (theDruleFork c2e435.1.size).2 c2e435 = true := by
  decide +kernel

/-- Cut subtree 436 of a hubcap search of the hub size 9 presentation. -/
def c2e436 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .left])

theorem c2e436_ok :
    c2At c2e436.1.size theRedpart (theDruleFork c2e436.1.size).1
      (theDruleFork c2e436.1.size).2 c2e436 = true := by
  decide +kernel

/-- Cut subtree 437 of a hubcap search of the hub size 9 presentation. -/
def c2e437 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .left])

theorem c2e437_ok :
    c2At c2e437.1.size theRedpart (theDruleFork c2e437.1.size).1
      (theDruleFork c2e437.1.size).2 c2e437 = true := by
  decide +kernel

/-- Cut subtree 438 of a hubcap search of the hub size 9 presentation. -/
def c2e438 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e438_ok :
    c2At c2e438.1.size theRedpart (theDruleFork c2e438.1.size).1
      (theDruleFork c2e438.1.size).2 c2e438 = true := by
  decide +kernel

/-- Cut subtree 439 of a hubcap search of the hub size 9 presentation. -/
def c2e439 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e439_ok :
    c2At c2e439.1.size theRedpart (theDruleFork c2e439.1.size).1
      (theDruleFork c2e439.1.size).2 c2e439 = true := by
  decide +kernel

/-- Cut subtree 440 of a hubcap search of the hub size 9 presentation. -/
def c2e440 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e440_ok :
    c2At c2e440.1.size theRedpart (theDruleFork c2e440.1.size).1
      (theDruleFork c2e440.1.size).2 c2e440 = true := by
  decide +kernel

/-- Cut subtree 441 of a hubcap search of the hub size 9 presentation. -/
def c2e441 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e441_ok :
    c2At c2e441.1.size theRedpart (theDruleFork c2e441.1.size).1
      (theDruleFork c2e441.1.size).2 c2e441 = true := by
  decide +kernel

/-- Cut subtree 442 of a hubcap search of the hub size 9 presentation. -/
def c2e442 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e442_ok :
    c2At c2e442.1.size theRedpart (theDruleFork c2e442.1.size).1
      (theDruleFork c2e442.1.size).2 c2e442 = true := by
  decide +kernel

/-- Cut subtree 443 of a hubcap search of the hub size 9 presentation. -/
def c2e443 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e443_ok :
    c2At c2e443.1.size theRedpart (theDruleFork c2e443.1.size).1
      (theDruleFork c2e443.1.size).2 c2e443 = true := by
  decide +kernel

/-- Cut subtree 444 of a hubcap search of the hub size 9 presentation. -/
def c2e444 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e444_ok :
    c2At c2e444.1.size theRedpart (theDruleFork c2e444.1.size).1
      (theDruleFork c2e444.1.size).2 c2e444 = true := by
  decide +kernel

/-- Cut subtree 445 of a hubcap search of the hub size 9 presentation. -/
def c2e445 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e445_ok :
    c2At c2e445.1.size theRedpart (theDruleFork c2e445.1.size).1
      (theDruleFork c2e445.1.size).2 c2e445 = true := by
  decide +kernel

/-- Cut subtree 446 of a hubcap search of the hub size 9 presentation. -/
def c2e446 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e446_ok :
    c2At c2e446.1.size theRedpart (theDruleFork c2e446.1.size).1
      (theDruleFork c2e446.1.size).2 c2e446 = true := by
  decide +kernel

/-- Cut subtree 447 of a hubcap search of the hub size 9 presentation. -/
def c2e447 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e447_ok :
    c2At c2e447.1.size theRedpart (theDruleFork c2e447.1.size).1
      (theDruleFork c2e447.1.size).2 c2e447 = true := by
  decide +kernel

/-- Cut subtree 448 of a hubcap search of the hub size 9 presentation. -/
def c2e448 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr66 .pr59
    (.cons .pr67 .pr56 (.cons .pr67 .pr79 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right])

theorem c2e448_ok :
    c2At c2e448.1.size theRedpart (theDruleFork c2e448.1.size).1
      (theDruleFork c2e448.1.size).2 c2e448 = true := by
  decide +kernel

/-- Cut subtree 449 of a hubcap search of the hub size 9 presentation. -/
def c2e449 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.left])

theorem c2e449_ok :
    c2At c2e449.1.size theRedpart (theDruleFork c2e449.1.size).1
      (theDruleFork c2e449.1.size).2 c2e449 = true := by
  decide +kernel

/-- Cut subtree 450 of a hubcap search of the hub size 9 presentation. -/
def c2e450 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .left])

theorem c2e450_ok :
    c2At c2e450.1.size theRedpart (theDruleFork c2e450.1.size).1
      (theDruleFork c2e450.1.size).2 c2e450 = true := by
  decide +kernel

/-- Cut subtree 451 of a hubcap search of the hub size 9 presentation. -/
def c2e451 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .left])

theorem c2e451_ok :
    c2At c2e451.1.size theRedpart (theDruleFork c2e451.1.size).1
      (theDruleFork c2e451.1.size).2 c2e451 = true := by
  decide +kernel

/-- Cut subtree 452 of a hubcap search of the hub size 9 presentation. -/
def c2e452 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .left])

theorem c2e452_ok :
    c2At c2e452.1.size theRedpart (theDruleFork c2e452.1.size).1
      (theDruleFork c2e452.1.size).2 c2e452 = true := by
  decide +kernel

/-- Cut subtree 453 of a hubcap search of the hub size 9 presentation. -/
def c2e453 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .left])

theorem c2e453_ok :
    c2At c2e453.1.size theRedpart (theDruleFork c2e453.1.size).1
      (theDruleFork c2e453.1.size).2 c2e453 = true := by
  decide +kernel

/-- The cut subtrees of part 6. -/
def cut6Entries : List (Part × ℕ × ℤ × List C2Dir) :=
  [c2e389, c2e390, c2e391, c2e392, c2e393, c2e394, c2e395, c2e396, c2e397, c2e398, c2e399, c2e400,
    c2e401, c2e402, c2e403, c2e404, c2e405, c2e406, c2e407, c2e408, c2e409, c2e410, c2e411, c2e412,
    c2e413, c2e414, c2e415, c2e416, c2e417, c2e418, c2e419, c2e420, c2e421, c2e422, c2e423, c2e424,
    c2e425, c2e426, c2e427, c2e428, c2e429, c2e430, c2e431, c2e432, c2e433, c2e434, c2e435, c2e436,
    c2e437, c2e438, c2e439, c2e440, c2e441, c2e442, c2e443, c2e444, c2e445, c2e446, c2e447, c2e448,
    c2e449, c2e450, c2e451, c2e452, c2e453]

theorem cut6Entries_ok : ∀ e ∈ cut6Entries,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
  refine List.forall_mem_cons.2 ⟨c2e389_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e390_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e391_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e392_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e393_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e394_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e395_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e396_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e397_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e398_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e399_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e400_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e401_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e402_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e403_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e404_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e405_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e406_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e407_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e408_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e409_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e410_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e411_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e412_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e413_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e414_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e415_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e416_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e417_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e418_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e419_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e420_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e421_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e422_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e423_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e424_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e425_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e426_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e427_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e428_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e429_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e430_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e431_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e432_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e433_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e434_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e435_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e436_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e437_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e438_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e439_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e440_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e441_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e442_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e443_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e444_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e445_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e446_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e447_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e448_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e449_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e450_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e451_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e452_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e453_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present9
