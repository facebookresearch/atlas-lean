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
# Presentation for hub size 9, hubcap search part 7

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): subtrees of the discharging searches of heavy hubcaps of the presentation for
hub size 9, each checked by the kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Cut subtree 454 of a hubcap search of the hub size 9 presentation. -/
def c2e454 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e454_ok :
    c2At c2e454.1.size theRedpart (theDruleFork c2e454.1.size).1
      (theDruleFork c2e454.1.size).2 c2e454 = true := by
  decide +kernel

/-- Cut subtree 455 of a hubcap search of the hub size 9 presentation. -/
def c2e455 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e455_ok :
    c2At c2e455.1.size theRedpart (theDruleFork c2e455.1.size).1
      (theDruleFork c2e455.1.size).2 c2e455 = true := by
  decide +kernel

/-- Cut subtree 456 of a hubcap search of the hub size 9 presentation. -/
def c2e456 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e456_ok :
    c2At c2e456.1.size theRedpart (theDruleFork c2e456.1.size).1
      (theDruleFork c2e456.1.size).2 c2e456 = true := by
  decide +kernel

/-- Cut subtree 457 of a hubcap search of the hub size 9 presentation. -/
def c2e457 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e457_ok :
    c2At c2e457.1.size theRedpart (theDruleFork c2e457.1.size).1
      (theDruleFork c2e457.1.size).2 c2e457 = true := by
  decide +kernel

/-- Cut subtree 458 of a hubcap search of the hub size 9 presentation. -/
def c2e458 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e458_ok :
    c2At c2e458.1.size theRedpart (theDruleFork c2e458.1.size).1
      (theDruleFork c2e458.1.size).2 c2e458 = true := by
  decide +kernel

/-- Cut subtree 459 of a hubcap search of the hub size 9 presentation. -/
def c2e459 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e459_ok :
    c2At c2e459.1.size theRedpart (theDruleFork c2e459.1.size).1
      (theDruleFork c2e459.1.size).2 c2e459 = true := by
  decide +kernel

/-- Cut subtree 460 of a hubcap search of the hub size 9 presentation. -/
def c2e460 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e460_ok :
    c2At c2e460.1.size theRedpart (theDruleFork c2e460.1.size).1
      (theDruleFork c2e460.1.size).2 c2e460 = true := by
  decide +kernel

/-- Cut subtree 461 of a hubcap search of the hub size 9 presentation. -/
def c2e461 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e461_ok :
    c2At c2e461.1.size theRedpart (theDruleFork c2e461.1.size).1
      (theDruleFork c2e461.1.size).2 c2e461 = true := by
  decide +kernel

/-- Cut subtree 462 of a hubcap search of the hub size 9 presentation. -/
def c2e462 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e462_ok :
    c2At c2e462.1.size theRedpart (theDruleFork c2e462.1.size).1
      (theDruleFork c2e462.1.size).2 c2e462 = true := by
  decide +kernel

/-- Cut subtree 463 of a hubcap search of the hub size 9 presentation. -/
def c2e463 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e463_ok :
    c2At c2e463.1.size theRedpart (theDruleFork c2e463.1.size).1
      (theDruleFork c2e463.1.size).2 c2e463 = true := by
  decide +kernel

/-- Cut subtree 464 of a hubcap search of the hub size 9 presentation. -/
def c2e464 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr59 .pr55
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right])

theorem c2e464_ok :
    c2At c2e464.1.size theRedpart (theDruleFork c2e464.1.size).1
      (theDruleFork c2e464.1.size).2 c2e464 = true := by
  decide +kernel

/-- Cut subtree 465 of a hubcap search of the hub size 9 presentation. -/
def c2e465 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr69 .pr69
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.left])

theorem c2e465_ok :
    c2At c2e465.1.size theRedpart (theDruleFork c2e465.1.size).1
      (theDruleFork c2e465.1.size).2 c2e465 = true := by
  decide +kernel

/-- Cut subtree 466 of a hubcap search of the hub size 9 presentation. -/
def c2e466 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr69 .pr69
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .left])

theorem c2e466_ok :
    c2At c2e466.1.size theRedpart (theDruleFork c2e466.1.size).1
      (theDruleFork c2e466.1.size).2 c2e466 = true := by
  decide +kernel

/-- Cut subtree 467 of a hubcap search of the hub size 9 presentation. -/
def c2e467 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr69 .pr69
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .left])

theorem c2e467_ok :
    c2At c2e467.1.size theRedpart (theDruleFork c2e467.1.size).1
      (theDruleFork c2e467.1.size).2 c2e467 = true := by
  decide +kernel

/-- Cut subtree 468 of a hubcap search of the hub size 9 presentation. -/
def c2e468 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr69 .pr69
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .left])

theorem c2e468_ok :
    c2At c2e468.1.size theRedpart (theDruleFork c2e468.1.size).1
      (theDruleFork c2e468.1.size).2 c2e468 = true := by
  decide +kernel

/-- Cut subtree 469 of a hubcap search of the hub size 9 presentation. -/
def c2e469 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr69 .pr69
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .left])

theorem c2e469_ok :
    c2At c2e469.1.size theRedpart (theDruleFork c2e469.1.size).1
      (theDruleFork c2e469.1.size).2 c2e469 = true := by
  decide +kernel

/-- Cut subtree 470 of a hubcap search of the hub size 9 presentation. -/
def c2e470 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr69 .pr69
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e470_ok :
    c2At c2e470.1.size theRedpart (theDruleFork c2e470.1.size).1
      (theDruleFork c2e470.1.size).2 c2e470 = true := by
  decide +kernel

/-- Cut subtree 471 of a hubcap search of the hub size 9 presentation. -/
def c2e471 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr69 .pr69
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e471_ok :
    c2At c2e471.1.size theRedpart (theDruleFork c2e471.1.size).1
      (theDruleFork c2e471.1.size).2 c2e471 = true := by
  decide +kernel

/-- Cut subtree 472 of a hubcap search of the hub size 9 presentation. -/
def c2e472 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr69 .pr69
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e472_ok :
    c2At c2e472.1.size theRedpart (theDruleFork c2e472.1.size).1
      (theDruleFork c2e472.1.size).2 c2e472 = true := by
  decide +kernel

/-- Cut subtree 473 of a hubcap search of the hub size 9 presentation. -/
def c2e473 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr69 .pr69
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e473_ok :
    c2At c2e473.1.size theRedpart (theDruleFork c2e473.1.size).1
      (theDruleFork c2e473.1.size).2 c2e473 = true := by
  decide +kernel

/-- Cut subtree 474 of a hubcap search of the hub size 9 presentation. -/
def c2e474 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr56 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons6 .pr69 .pr69
    (.cons .pr67 .pr56 (.cons .pr67 .pr56 (.cons .pr56 .pr59 (.cons .pr67 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e474_ok :
    c2At c2e474.1.size theRedpart (theDruleFork c2e474.1.size).1
      (theDruleFork c2e474.1.size).2 c2e474 = true := by
  decide +kernel

/-- Cut subtree 475 of a hubcap search of the hub size 9 presentation. -/
def c2e475 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.left])

theorem c2e475_ok :
    c2At c2e475.1.size theRedpart (theDruleFork c2e475.1.size).1
      (theDruleFork c2e475.1.size).2 c2e475 = true := by
  decide +kernel

/-- Cut subtree 476 of a hubcap search of the hub size 9 presentation. -/
def c2e476 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .left])

theorem c2e476_ok :
    c2At c2e476.1.size theRedpart (theDruleFork c2e476.1.size).1
      (theDruleFork c2e476.1.size).2 c2e476 = true := by
  decide +kernel

/-- Cut subtree 477 of a hubcap search of the hub size 9 presentation. -/
def c2e477 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .left])

theorem c2e477_ok :
    c2At c2e477.1.size theRedpart (theDruleFork c2e477.1.size).1
      (theDruleFork c2e477.1.size).2 c2e477 = true := by
  decide +kernel

/-- Cut subtree 478 of a hubcap search of the hub size 9 presentation. -/
def c2e478 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .left])

theorem c2e478_ok :
    c2At c2e478.1.size theRedpart (theDruleFork c2e478.1.size).1
      (theDruleFork c2e478.1.size).2 c2e478 = true := by
  decide +kernel

/-- Cut subtree 479 of a hubcap search of the hub size 9 presentation. -/
def c2e479 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .left])

theorem c2e479_ok :
    c2At c2e479.1.size theRedpart (theDruleFork c2e479.1.size).1
      (theDruleFork c2e479.1.size).2 c2e479 = true := by
  decide +kernel

/-- Cut subtree 480 of a hubcap search of the hub size 9 presentation. -/
def c2e480 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e480_ok :
    c2At c2e480.1.size theRedpart (theDruleFork c2e480.1.size).1
      (theDruleFork c2e480.1.size).2 c2e480 = true := by
  decide +kernel

/-- Cut subtree 481 of a hubcap search of the hub size 9 presentation. -/
def c2e481 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e481_ok :
    c2At c2e481.1.size theRedpart (theDruleFork c2e481.1.size).1
      (theDruleFork c2e481.1.size).2 c2e481 = true := by
  decide +kernel

/-- Cut subtree 482 of a hubcap search of the hub size 9 presentation. -/
def c2e482 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e482_ok :
    c2At c2e482.1.size theRedpart (theDruleFork c2e482.1.size).1
      (theDruleFork c2e482.1.size).2 c2e482 = true := by
  decide +kernel

/-- Cut subtree 483 of a hubcap search of the hub size 9 presentation. -/
def c2e483 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e483_ok :
    c2At c2e483.1.size theRedpart (theDruleFork c2e483.1.size).1
      (theDruleFork c2e483.1.size).2 c2e483 = true := by
  decide +kernel

/-- Cut subtree 484 of a hubcap search of the hub size 9 presentation. -/
def c2e484 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e484_ok :
    c2At c2e484.1.size theRedpart (theDruleFork c2e484.1.size).1
      (theDruleFork c2e484.1.size).2 c2e484 = true := by
  decide +kernel

/-- Cut subtree 485 of a hubcap search of the hub size 9 presentation. -/
def c2e485 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e485_ok :
    c2At c2e485.1.size theRedpart (theDruleFork c2e485.1.size).1
      (theDruleFork c2e485.1.size).2 c2e485 = true := by
  decide +kernel

/-- Cut subtree 486 of a hubcap search of the hub size 9 presentation. -/
def c2e486 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e486_ok :
    c2At c2e486.1.size theRedpart (theDruleFork c2e486.1.size).1
      (theDruleFork c2e486.1.size).2 c2e486 = true := by
  decide +kernel

/-- Cut subtree 487 of a hubcap search of the hub size 9 presentation. -/
def c2e487 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e487_ok :
    c2At c2e487.1.size theRedpart (theDruleFork c2e487.1.size).1
      (theDruleFork c2e487.1.size).2 c2e487 = true := by
  decide +kernel

/-- Cut subtree 488 of a hubcap search of the hub size 9 presentation. -/
def c2e488 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e488_ok :
    c2At c2e488.1.size theRedpart (theDruleFork c2e488.1.size).1
      (theDruleFork c2e488.1.size).2 c2e488 = true := by
  decide +kernel

/-- Cut subtree 489 of a hubcap search of the hub size 9 presentation. -/
def c2e489 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e489_ok :
    c2At c2e489.1.size theRedpart (theDruleFork c2e489.1.size).1
      (theDruleFork c2e489.1.size).2 c2e489 = true := by
  decide +kernel

/-- Cut subtree 490 of a hubcap search of the hub size 9 presentation. -/
def c2e490 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .left])

theorem c2e490_ok :
    c2At c2e490.1.size theRedpart (theDruleFork c2e490.1.size).1
      (theDruleFork c2e490.1.size).2 c2e490 = true := by
  decide +kernel

/-- Cut subtree 491 of a hubcap search of the hub size 9 presentation. -/
def c2e491 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e491_ok :
    c2At c2e491.1.size theRedpart (theDruleFork c2e491.1.size).1
      (theDruleFork c2e491.1.size).2 c2e491 = true := by
  decide +kernel

/-- Cut subtree 492 of a hubcap search of the hub size 9 presentation. -/
def c2e492 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e492_ok :
    c2At c2e492.1.size theRedpart (theDruleFork c2e492.1.size).1
      (theDruleFork c2e492.1.size).2 c2e492 = true := by
  decide +kernel

/-- Cut subtree 493 of a hubcap search of the hub size 9 presentation. -/
def c2e493 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e493_ok :
    c2At c2e493.1.size theRedpart (theDruleFork c2e493.1.size).1
      (theDruleFork c2e493.1.size).2 c2e493 = true := by
  decide +kernel

/-- Cut subtree 494 of a hubcap search of the hub size 9 presentation. -/
def c2e494 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e494_ok :
    c2At c2e494.1.size theRedpart (theDruleFork c2e494.1.size).1
      (theDruleFork c2e494.1.size).2 c2e494 = true := by
  decide +kernel

/-- Cut subtree 495 of a hubcap search of the hub size 9 presentation. -/
def c2e495 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e495_ok :
    c2At c2e495.1.size theRedpart (theDruleFork c2e495.1.size).1
      (theDruleFork c2e495.1.size).2 c2e495 = true := by
  decide +kernel

/-- Cut subtree 496 of a hubcap search of the hub size 9 presentation. -/
def c2e496 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e496_ok :
    c2At c2e496.1.size theRedpart (theDruleFork c2e496.1.size).1
      (theDruleFork c2e496.1.size).2 c2e496 = true := by
  decide +kernel

/-- Cut subtree 497 of a hubcap search of the hub size 9 presentation. -/
def c2e497 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e497_ok :
    c2At c2e497.1.size theRedpart (theDruleFork c2e497.1.size).1
      (theDruleFork c2e497.1.size).2 c2e497 = true := by
  decide +kernel

/-- Cut subtree 498 of a hubcap search of the hub size 9 presentation. -/
def c2e498 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr88 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr79 .pr69 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right])

theorem c2e498_ok :
    c2At c2e498.1.size theRedpart (theDruleFork c2e498.1.size).1
      (theDruleFork c2e498.1.size).2 c2e498 = true := by
  decide +kernel

/-- Cut subtree 499 of a hubcap search of the hub size 9 presentation. -/
def c2e499 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.left])

theorem c2e499_ok :
    c2At c2e499.1.size theRedpart (theDruleFork c2e499.1.size).1
      (theDruleFork c2e499.1.size).2 c2e499 = true := by
  decide +kernel

/-- Cut subtree 500 of a hubcap search of the hub size 9 presentation. -/
def c2e500 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .left])

theorem c2e500_ok :
    c2At c2e500.1.size theRedpart (theDruleFork c2e500.1.size).1
      (theDruleFork c2e500.1.size).2 c2e500 = true := by
  decide +kernel

/-- Cut subtree 501 of a hubcap search of the hub size 9 presentation. -/
def c2e501 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .left])

theorem c2e501_ok :
    c2At c2e501.1.size theRedpart (theDruleFork c2e501.1.size).1
      (theDruleFork c2e501.1.size).2 c2e501 = true := by
  decide +kernel

/-- Cut subtree 502 of a hubcap search of the hub size 9 presentation. -/
def c2e502 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .right, .left])

theorem c2e502_ok :
    c2At c2e502.1.size theRedpart (theDruleFork c2e502.1.size).1
      (theDruleFork c2e502.1.size).2 c2e502 = true := by
  decide +kernel

/-- Cut subtree 503 of a hubcap search of the hub size 9 presentation. -/
def c2e503 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .left])

theorem c2e503_ok :
    c2At c2e503.1.size theRedpart (theDruleFork c2e503.1.size).1
      (theDruleFork c2e503.1.size).2 c2e503 = true := by
  decide +kernel

/-- Cut subtree 504 of a hubcap search of the hub size 9 presentation. -/
def c2e504 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e504_ok :
    c2At c2e504.1.size theRedpart (theDruleFork c2e504.1.size).1
      (theDruleFork c2e504.1.size).2 c2e504 = true := by
  decide +kernel

/-- Cut subtree 505 of a hubcap search of the hub size 9 presentation. -/
def c2e505 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e505_ok :
    c2At c2e505.1.size theRedpart (theDruleFork c2e505.1.size).1
      (theDruleFork c2e505.1.size).2 c2e505 = true := by
  decide +kernel

/-- Cut subtree 506 of a hubcap search of the hub size 9 presentation. -/
def c2e506 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e506_ok :
    c2At c2e506.1.size theRedpart (theDruleFork c2e506.1.size).1
      (theDruleFork c2e506.1.size).2 c2e506 = true := by
  decide +kernel

/-- Cut subtree 507 of a hubcap search of the hub size 9 presentation. -/
def c2e507 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e507_ok :
    c2At c2e507.1.size theRedpart (theDruleFork c2e507.1.size).1
      (theDruleFork c2e507.1.size).2 c2e507 = true := by
  decide +kernel

/-- Cut subtree 508 of a hubcap search of the hub size 9 presentation. -/
def c2e508 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e508_ok :
    c2At c2e508.1.size theRedpart (theDruleFork c2e508.1.size).1
      (theDruleFork c2e508.1.size).2 c2e508 = true := by
  decide +kernel

/-- Cut subtree 509 of a hubcap search of the hub size 9 presentation. -/
def c2e509 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e509_ok :
    c2At c2e509.1.size theRedpart (theDruleFork c2e509.1.size).1
      (theDruleFork c2e509.1.size).2 c2e509 = true := by
  decide +kernel

/-- Cut subtree 510 of a hubcap search of the hub size 9 presentation. -/
def c2e510 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e510_ok :
    c2At c2e510.1.size theRedpart (theDruleFork c2e510.1.size).1
      (theDruleFork c2e510.1.size).2 c2e510 = true := by
  decide +kernel

/-- Cut subtree 511 of a hubcap search of the hub size 9 presentation. -/
def c2e511 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right])

theorem c2e511_ok :
    c2At c2e511.1.size theRedpart (theDruleFork c2e511.1.size).1
      (theDruleFork c2e511.1.size).2 c2e511 = true := by
  decide +kernel

/-- Cut subtree 512 of a hubcap search of the hub size 9 presentation. -/
def c2e512 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.left])

theorem c2e512_ok :
    c2At c2e512.1.size theRedpart (theDruleFork c2e512.1.size).1
      (theDruleFork c2e512.1.size).2 c2e512 = true := by
  decide +kernel

/-- Cut subtree 513 of a hubcap search of the hub size 9 presentation. -/
def c2e513 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .left])

theorem c2e513_ok :
    c2At c2e513.1.size theRedpart (theDruleFork c2e513.1.size).1
      (theDruleFork c2e513.1.size).2 c2e513 = true := by
  decide +kernel

/-- Cut subtree 514 of a hubcap search of the hub size 9 presentation. -/
def c2e514 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .left])

theorem c2e514_ok :
    c2At c2e514.1.size theRedpart (theDruleFork c2e514.1.size).1
      (theDruleFork c2e514.1.size).2 c2e514 = true := by
  decide +kernel

/-- Cut subtree 515 of a hubcap search of the hub size 9 presentation. -/
def c2e515 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .right, .left])

theorem c2e515_ok :
    c2At c2e515.1.size theRedpart (theDruleFork c2e515.1.size).1
      (theDruleFork c2e515.1.size).2 c2e515 = true := by
  decide +kernel

/-- Cut subtree 516 of a hubcap search of the hub size 9 presentation. -/
def c2e516 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr56 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr78 .pr69 (.cons .pr55 .pr69 .nil))))))))), 2,
    8, [.right, .right, .right, .right])

theorem c2e516_ok :
    c2At c2e516.1.size theRedpart (theDruleFork c2e516.1.size).1
      (theDruleFork c2e516.1.size).2 c2e516 = true := by
  decide +kernel

/-- Cut subtree 517 of a hubcap search of the hub size 9 presentation. -/
def c2e517 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr88 .pr69 (.cons .pr55 .pr55 .nil))))))))), 2,
    8, [.left])

theorem c2e517_ok :
    c2At c2e517.1.size theRedpart (theDruleFork c2e517.1.size).1
      (theDruleFork c2e517.1.size).2 c2e517 = true := by
  decide +kernel

/-- Cut subtree 518 of a hubcap search of the hub size 9 presentation. -/
def c2e518 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr88 .pr69 (.cons .pr55 .pr55 .nil))))))))), 2,
    8, [.right, .left])

theorem c2e518_ok :
    c2At c2e518.1.size theRedpart (theDruleFork c2e518.1.size).1
      (theDruleFork c2e518.1.size).2 c2e518 = true := by
  decide +kernel

/-- Cut subtree 519 of a hubcap search of the hub size 9 presentation. -/
def c2e519 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr88 .pr69 (.cons .pr55 .pr55 .nil))))))))), 2,
    8, [.right, .right, .left])

theorem c2e519_ok :
    c2At c2e519.1.size theRedpart (theDruleFork c2e519.1.size).1
      (theDruleFork c2e519.1.size).2 c2e519 = true := by
  decide +kernel

/-- Cut subtree 520 of a hubcap search of the hub size 9 presentation. -/
def c2e520 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr88 .pr69 (.cons .pr55 .pr55 .nil))))))))), 2,
    8, [.right, .right, .right, .left])

theorem c2e520_ok :
    c2At c2e520.1.size theRedpart (theDruleFork c2e520.1.size).1
      (theDruleFork c2e520.1.size).2 c2e520 = true := by
  decide +kernel

/-- Cut subtree 521 of a hubcap search of the hub size 9 presentation. -/
def c2e521 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr88 .pr69 (.cons .pr55 .pr55 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .left])

theorem c2e521_ok :
    c2At c2e521.1.size theRedpart (theDruleFork c2e521.1.size).1
      (theDruleFork c2e521.1.size).2 c2e521 = true := by
  decide +kernel

/-- Cut subtree 522 of a hubcap search of the hub size 9 presentation. -/
def c2e522 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr88 .pr69 (.cons .pr55 .pr55 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e522_ok :
    c2At c2e522.1.size theRedpart (theDruleFork c2e522.1.size).1
      (theDruleFork c2e522.1.size).2 c2e522 = true := by
  decide +kernel

/-- Cut subtree 523 of a hubcap search of the hub size 9 presentation. -/
def c2e523 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr88 .pr69 (.cons .pr55 .pr55 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e523_ok :
    c2At c2e523.1.size theRedpart (theDruleFork c2e523.1.size).1
      (theDruleFork c2e523.1.size).2 c2e523 = true := by
  decide +kernel

/-- Cut subtree 524 of a hubcap search of the hub size 9 presentation. -/
def c2e524 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr88 .pr69 (.cons .pr55 .pr55 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e524_ok :
    c2At c2e524.1.size theRedpart (theDruleFork c2e524.1.size).1
      (theDruleFork c2e524.1.size).2 c2e524 = true := by
  decide +kernel

/-- Cut subtree 525 of a hubcap search of the hub size 9 presentation. -/
def c2e525 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr88 .pr69 (.cons .pr55 .pr55 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e525_ok :
    c2At c2e525.1.size theRedpart (theDruleFork c2e525.1.size).1
      (theDruleFork c2e525.1.size).2 c2e525 = true := by
  decide +kernel

/-- Cut subtree 526 of a hubcap search of the hub size 9 presentation. -/
def c2e526 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr88 .pr69 (.cons .pr55 .pr55 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e526_ok :
    c2At c2e526.1.size theRedpart (theDruleFork c2e526.1.size).1
      (theDruleFork c2e526.1.size).2 c2e526 = true := by
  decide +kernel

/-- Cut subtree 527 of a hubcap search of the hub size 9 presentation. -/
def c2e527 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr88 .pr69 (.cons .pr55 .pr55 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e527_ok :
    c2At c2e527.1.size theRedpart (theDruleFork c2e527.1.size).1
      (theDruleFork c2e527.1.size).2 c2e527 = true := by
  decide +kernel

/-- Cut subtree 528 of a hubcap search of the hub size 9 presentation. -/
def c2e528 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr69 (.cons .pr55 .pr55 (.cons .pr88 .pr69 (.cons .pr55 .pr55 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e528_ok :
    c2At c2e528.1.size theRedpart (theDruleFork c2e528.1.size).1
      (theDruleFork c2e528.1.size).2 c2e528 = true := by
  decide +kernel

/-- Cut subtree 529 of a hubcap search of the hub size 9 presentation. -/
def c2e529 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.left])

theorem c2e529_ok :
    c2At c2e529.1.size theRedpart (theDruleFork c2e529.1.size).1
      (theDruleFork c2e529.1.size).2 c2e529 = true := by
  decide +kernel

/-- Cut subtree 530 of a hubcap search of the hub size 9 presentation. -/
def c2e530 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .left])

theorem c2e530_ok :
    c2At c2e530.1.size theRedpart (theDruleFork c2e530.1.size).1
      (theDruleFork c2e530.1.size).2 c2e530 = true := by
  decide +kernel

/-- Cut subtree 531 of a hubcap search of the hub size 9 presentation. -/
def c2e531 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .left])

theorem c2e531_ok :
    c2At c2e531.1.size theRedpart (theDruleFork c2e531.1.size).1
      (theDruleFork c2e531.1.size).2 c2e531 = true := by
  decide +kernel

/-- Cut subtree 532 of a hubcap search of the hub size 9 presentation. -/
def c2e532 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .left])

theorem c2e532_ok :
    c2At c2e532.1.size theRedpart (theDruleFork c2e532.1.size).1
      (theDruleFork c2e532.1.size).2 c2e532 = true := by
  decide +kernel

/-- Cut subtree 533 of a hubcap search of the hub size 9 presentation. -/
def c2e533 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .left])

theorem c2e533_ok :
    c2At c2e533.1.size theRedpart (theDruleFork c2e533.1.size).1
      (theDruleFork c2e533.1.size).2 c2e533 = true := by
  decide +kernel

/-- Cut subtree 534 of a hubcap search of the hub size 9 presentation. -/
def c2e534 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e534_ok :
    c2At c2e534.1.size theRedpart (theDruleFork c2e534.1.size).1
      (theDruleFork c2e534.1.size).2 c2e534 = true := by
  decide +kernel

/-- Cut subtree 535 of a hubcap search of the hub size 9 presentation. -/
def c2e535 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e535_ok :
    c2At c2e535.1.size theRedpart (theDruleFork c2e535.1.size).1
      (theDruleFork c2e535.1.size).2 c2e535 = true := by
  decide +kernel

/-- Cut subtree 536 of a hubcap search of the hub size 9 presentation. -/
def c2e536 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e536_ok :
    c2At c2e536.1.size theRedpart (theDruleFork c2e536.1.size).1
      (theDruleFork c2e536.1.size).2 c2e536 = true := by
  decide +kernel

/-- Cut subtree 537 of a hubcap search of the hub size 9 presentation. -/
def c2e537 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e537_ok :
    c2At c2e537.1.size theRedpart (theDruleFork c2e537.1.size).1
      (theDruleFork c2e537.1.size).2 c2e537 = true := by
  decide +kernel

/-- Cut subtree 538 of a hubcap search of the hub size 9 presentation. -/
def c2e538 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e538_ok :
    c2At c2e538.1.size theRedpart (theDruleFork c2e538.1.size).1
      (theDruleFork c2e538.1.size).2 c2e538 = true := by
  decide +kernel

/-- Cut subtree 539 of a hubcap search of the hub size 9 presentation. -/
def c2e539 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e539_ok :
    c2At c2e539.1.size theRedpart (theDruleFork c2e539.1.size).1
      (theDruleFork c2e539.1.size).2 c2e539 = true := by
  decide +kernel

/-- Cut subtree 540 of a hubcap search of the hub size 9 presentation. -/
def c2e540 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e540_ok :
    c2At c2e540.1.size theRedpart (theDruleFork c2e540.1.size).1
      (theDruleFork c2e540.1.size).2 c2e540 = true := by
  decide +kernel

/-- Cut subtree 541 of a hubcap search of the hub size 9 presentation. -/
def c2e541 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e541_ok :
    c2At c2e541.1.size theRedpart (theDruleFork c2e541.1.size).1
      (theDruleFork c2e541.1.size).2 c2e541 = true := by
  decide +kernel

/-- Cut subtree 542 of a hubcap search of the hub size 9 presentation. -/
def c2e542 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e542_ok :
    c2At c2e542.1.size theRedpart (theDruleFork c2e542.1.size).1
      (theDruleFork c2e542.1.size).2 c2e542 = true := by
  decide +kernel

/-- Cut subtree 543 of a hubcap search of the hub size 9 presentation. -/
def c2e543 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e543_ok :
    c2At c2e543.1.size theRedpart (theDruleFork c2e543.1.size).1
      (theDruleFork c2e543.1.size).2 c2e543 = true := by
  decide +kernel

/-- Cut subtree 544 of a hubcap search of the hub size 9 presentation. -/
def c2e544 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .left])

theorem c2e544_ok :
    c2At c2e544.1.size theRedpart (theDruleFork c2e544.1.size).1
      (theDruleFork c2e544.1.size).2 c2e544 = true := by
  decide +kernel

/-- Cut subtree 545 of a hubcap search of the hub size 9 presentation. -/
def c2e545 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e545_ok :
    c2At c2e545.1.size theRedpart (theDruleFork c2e545.1.size).1
      (theDruleFork c2e545.1.size).2 c2e545 = true := by
  decide +kernel

/-- Cut subtree 546 of a hubcap search of the hub size 9 presentation. -/
def c2e546 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e546_ok :
    c2At c2e546.1.size theRedpart (theDruleFork c2e546.1.size).1
      (theDruleFork c2e546.1.size).2 c2e546 = true := by
  decide +kernel

/-- Cut subtree 547 of a hubcap search of the hub size 9 presentation. -/
def c2e547 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e547_ok :
    c2At c2e547.1.size theRedpart (theDruleFork c2e547.1.size).1
      (theDruleFork c2e547.1.size).2 c2e547 = true := by
  decide +kernel

/-- Cut subtree 548 of a hubcap search of the hub size 9 presentation. -/
def c2e548 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e548_ok :
    c2At c2e548.1.size theRedpart (theDruleFork c2e548.1.size).1
      (theDruleFork c2e548.1.size).2 c2e548 = true := by
  decide +kernel

/-- Cut subtree 549 of a hubcap search of the hub size 9 presentation. -/
def c2e549 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e549_ok :
    c2At c2e549.1.size theRedpart (theDruleFork c2e549.1.size).1
      (theDruleFork c2e549.1.size).2 c2e549 = true := by
  decide +kernel

/-- Cut subtree 550 of a hubcap search of the hub size 9 presentation. -/
def c2e550 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e550_ok :
    c2At c2e550.1.size theRedpart (theDruleFork c2e550.1.size).1
      (theDruleFork c2e550.1.size).2 c2e550 = true := by
  decide +kernel

/-- The cut subtrees of part 7. -/
def cut7Entries : List (Part × ℕ × ℤ × List C2Dir) :=
  [c2e454, c2e455, c2e456, c2e457, c2e458, c2e459, c2e460, c2e461, c2e462, c2e463, c2e464, c2e465,
    c2e466, c2e467, c2e468, c2e469, c2e470, c2e471, c2e472, c2e473, c2e474, c2e475, c2e476, c2e477,
    c2e478, c2e479, c2e480, c2e481, c2e482, c2e483, c2e484, c2e485, c2e486, c2e487, c2e488, c2e489,
    c2e490, c2e491, c2e492, c2e493, c2e494, c2e495, c2e496, c2e497, c2e498, c2e499, c2e500, c2e501,
    c2e502, c2e503, c2e504, c2e505, c2e506, c2e507, c2e508, c2e509, c2e510, c2e511, c2e512, c2e513,
    c2e514, c2e515, c2e516, c2e517, c2e518, c2e519, c2e520, c2e521, c2e522, c2e523, c2e524, c2e525,
    c2e526, c2e527, c2e528, c2e529, c2e530, c2e531, c2e532, c2e533, c2e534, c2e535, c2e536, c2e537,
    c2e538, c2e539, c2e540, c2e541, c2e542, c2e543, c2e544, c2e545, c2e546, c2e547, c2e548, c2e549,
    c2e550]

theorem cut7Entries_ok : ∀ e ∈ cut7Entries,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
  refine List.forall_mem_cons.2 ⟨c2e454_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e455_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e456_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e457_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e458_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e459_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e460_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e461_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e462_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e463_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e464_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e465_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e466_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e467_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e468_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e469_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e470_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e471_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e472_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e473_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e474_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e475_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e476_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e477_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e478_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e479_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e480_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e481_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e482_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e483_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e484_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e485_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e486_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e487_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e488_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e489_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e490_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e491_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e492_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e493_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e494_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e495_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e496_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e497_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e498_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e499_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e500_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e501_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e502_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e503_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e504_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e505_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e506_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e507_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e508_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e509_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e510_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e511_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e512_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e513_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e514_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e515_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e516_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e517_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e518_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e519_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e520_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e521_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e522_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e523_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e524_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e525_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e526_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e527_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e528_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e529_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e530_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e531_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e532_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e533_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e534_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e535_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e536_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e537_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e538_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e539_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e540_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e541_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e542_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e543_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e544_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e545_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e546_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e547_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e548_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e549_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e550_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present9
