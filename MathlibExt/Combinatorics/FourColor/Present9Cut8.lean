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
# Presentation for hub size 9, hubcap search part 8

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): subtrees of the discharging searches of heavy hubcaps of the presentation for
hub size 9, each checked by the kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Cut subtree 551 of a hubcap search of the hub size 9 presentation. -/
def c2e551 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr56 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr69 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e551_ok :
    c2At c2e551.1.size theRedpart (theDruleFork c2e551.1.size).1
      (theDruleFork c2e551.1.size).2 c2e551 = true := by
  decide +kernel

/-- Cut subtree 552 of a hubcap search of the hub size 9 presentation. -/
def c2e552 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.left])

theorem c2e552_ok :
    c2At c2e552.1.size theRedpart (theDruleFork c2e552.1.size).1
      (theDruleFork c2e552.1.size).2 c2e552 = true := by
  decide +kernel

/-- Cut subtree 553 of a hubcap search of the hub size 9 presentation. -/
def c2e553 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .left])

theorem c2e553_ok :
    c2At c2e553.1.size theRedpart (theDruleFork c2e553.1.size).1
      (theDruleFork c2e553.1.size).2 c2e553 = true := by
  decide +kernel

/-- Cut subtree 554 of a hubcap search of the hub size 9 presentation. -/
def c2e554 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .left])

theorem c2e554_ok :
    c2At c2e554.1.size theRedpart (theDruleFork c2e554.1.size).1
      (theDruleFork c2e554.1.size).2 c2e554 = true := by
  decide +kernel

/-- Cut subtree 555 of a hubcap search of the hub size 9 presentation. -/
def c2e555 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .left])

theorem c2e555_ok :
    c2At c2e555.1.size theRedpart (theDruleFork c2e555.1.size).1
      (theDruleFork c2e555.1.size).2 c2e555 = true := by
  decide +kernel

/-- Cut subtree 556 of a hubcap search of the hub size 9 presentation. -/
def c2e556 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .left])

theorem c2e556_ok :
    c2At c2e556.1.size theRedpart (theDruleFork c2e556.1.size).1
      (theDruleFork c2e556.1.size).2 c2e556 = true := by
  decide +kernel

/-- Cut subtree 557 of a hubcap search of the hub size 9 presentation. -/
def c2e557 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e557_ok :
    c2At c2e557.1.size theRedpart (theDruleFork c2e557.1.size).1
      (theDruleFork c2e557.1.size).2 c2e557 = true := by
  decide +kernel

/-- Cut subtree 558 of a hubcap search of the hub size 9 presentation. -/
def c2e558 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e558_ok :
    c2At c2e558.1.size theRedpart (theDruleFork c2e558.1.size).1
      (theDruleFork c2e558.1.size).2 c2e558 = true := by
  decide +kernel

/-- Cut subtree 559 of a hubcap search of the hub size 9 presentation. -/
def c2e559 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e559_ok :
    c2At c2e559.1.size theRedpart (theDruleFork c2e559.1.size).1
      (theDruleFork c2e559.1.size).2 c2e559 = true := by
  decide +kernel

/-- Cut subtree 560 of a hubcap search of the hub size 9 presentation. -/
def c2e560 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e560_ok :
    c2At c2e560.1.size theRedpart (theDruleFork c2e560.1.size).1
      (theDruleFork c2e560.1.size).2 c2e560 = true := by
  decide +kernel

/-- Cut subtree 561 of a hubcap search of the hub size 9 presentation. -/
def c2e561 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e561_ok :
    c2At c2e561.1.size theRedpart (theDruleFork c2e561.1.size).1
      (theDruleFork c2e561.1.size).2 c2e561 = true := by
  decide +kernel

/-- Cut subtree 562 of a hubcap search of the hub size 9 presentation. -/
def c2e562 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e562_ok :
    c2At c2e562.1.size theRedpart (theDruleFork c2e562.1.size).1
      (theDruleFork c2e562.1.size).2 c2e562 = true := by
  decide +kernel

/-- Cut subtree 563 of a hubcap search of the hub size 9 presentation. -/
def c2e563 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e563_ok :
    c2At c2e563.1.size theRedpart (theDruleFork c2e563.1.size).1
      (theDruleFork c2e563.1.size).2 c2e563 = true := by
  decide +kernel

/-- Cut subtree 564 of a hubcap search of the hub size 9 presentation. -/
def c2e564 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e564_ok :
    c2At c2e564.1.size theRedpart (theDruleFork c2e564.1.size).1
      (theDruleFork c2e564.1.size).2 c2e564 = true := by
  decide +kernel

/-- Cut subtree 565 of a hubcap search of the hub size 9 presentation. -/
def c2e565 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e565_ok :
    c2At c2e565.1.size theRedpart (theDruleFork c2e565.1.size).1
      (theDruleFork c2e565.1.size).2 c2e565 = true := by
  decide +kernel

/-- Cut subtree 566 of a hubcap search of the hub size 9 presentation. -/
def c2e566 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr59 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right])

theorem c2e566_ok :
    c2At c2e566.1.size theRedpart (theDruleFork c2e566.1.size).1
      (theDruleFork c2e566.1.size).2 c2e566 = true := by
  decide +kernel

/-- Cut subtree 567 of a hubcap search of the hub size 9 presentation. -/
def c2e567 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.left])

theorem c2e567_ok :
    c2At c2e567.1.size theRedpart (theDruleFork c2e567.1.size).1
      (theDruleFork c2e567.1.size).2 c2e567 = true := by
  decide +kernel

/-- Cut subtree 568 of a hubcap search of the hub size 9 presentation. -/
def c2e568 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .left])

theorem c2e568_ok :
    c2At c2e568.1.size theRedpart (theDruleFork c2e568.1.size).1
      (theDruleFork c2e568.1.size).2 c2e568 = true := by
  decide +kernel

/-- Cut subtree 569 of a hubcap search of the hub size 9 presentation. -/
def c2e569 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .left])

theorem c2e569_ok :
    c2At c2e569.1.size theRedpart (theDruleFork c2e569.1.size).1
      (theDruleFork c2e569.1.size).2 c2e569 = true := by
  decide +kernel

/-- Cut subtree 570 of a hubcap search of the hub size 9 presentation. -/
def c2e570 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .left])

theorem c2e570_ok :
    c2At c2e570.1.size theRedpart (theDruleFork c2e570.1.size).1
      (theDruleFork c2e570.1.size).2 c2e570 = true := by
  decide +kernel

/-- Cut subtree 571 of a hubcap search of the hub size 9 presentation. -/
def c2e571 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .left])

theorem c2e571_ok :
    c2At c2e571.1.size theRedpart (theDruleFork c2e571.1.size).1
      (theDruleFork c2e571.1.size).2 c2e571 = true := by
  decide +kernel

/-- Cut subtree 572 of a hubcap search of the hub size 9 presentation. -/
def c2e572 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e572_ok :
    c2At c2e572.1.size theRedpart (theDruleFork c2e572.1.size).1
      (theDruleFork c2e572.1.size).2 c2e572 = true := by
  decide +kernel

/-- Cut subtree 573 of a hubcap search of the hub size 9 presentation. -/
def c2e573 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e573_ok :
    c2At c2e573.1.size theRedpart (theDruleFork c2e573.1.size).1
      (theDruleFork c2e573.1.size).2 c2e573 = true := by
  decide +kernel

/-- Cut subtree 574 of a hubcap search of the hub size 9 presentation. -/
def c2e574 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e574_ok :
    c2At c2e574.1.size theRedpart (theDruleFork c2e574.1.size).1
      (theDruleFork c2e574.1.size).2 c2e574 = true := by
  decide +kernel

/-- Cut subtree 575 of a hubcap search of the hub size 9 presentation. -/
def c2e575 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e575_ok :
    c2At c2e575.1.size theRedpart (theDruleFork c2e575.1.size).1
      (theDruleFork c2e575.1.size).2 c2e575 = true := by
  decide +kernel

/-- Cut subtree 576 of a hubcap search of the hub size 9 presentation. -/
def c2e576 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e576_ok :
    c2At c2e576.1.size theRedpart (theDruleFork c2e576.1.size).1
      (theDruleFork c2e576.1.size).2 c2e576 = true := by
  decide +kernel

/-- Cut subtree 577 of a hubcap search of the hub size 9 presentation. -/
def c2e577 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e577_ok :
    c2At c2e577.1.size theRedpart (theDruleFork c2e577.1.size).1
      (theDruleFork c2e577.1.size).2 c2e577 = true := by
  decide +kernel

/-- Cut subtree 578 of a hubcap search of the hub size 9 presentation. -/
def c2e578 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e578_ok :
    c2At c2e578.1.size theRedpart (theDruleFork c2e578.1.size).1
      (theDruleFork c2e578.1.size).2 c2e578 = true := by
  decide +kernel

/-- Cut subtree 579 of a hubcap search of the hub size 9 presentation. -/
def c2e579 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e579_ok :
    c2At c2e579.1.size theRedpart (theDruleFork c2e579.1.size).1
      (theDruleFork c2e579.1.size).2 c2e579 = true := by
  decide +kernel

/-- Cut subtree 580 of a hubcap search of the hub size 9 presentation. -/
def c2e580 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e580_ok :
    c2At c2e580.1.size theRedpart (theDruleFork c2e580.1.size).1
      (theDruleFork c2e580.1.size).2 c2e580 = true := by
  decide +kernel

/-- Cut subtree 581 of a hubcap search of the hub size 9 presentation. -/
def c2e581 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right])

theorem c2e581_ok :
    c2At c2e581.1.size theRedpart (theDruleFork c2e581.1.size).1
      (theDruleFork c2e581.1.size).2 c2e581 = true := by
  decide +kernel

/-- Cut subtree 582 of a hubcap search of the hub size 9 presentation. -/
def c2e582 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.left])

theorem c2e582_ok :
    c2At c2e582.1.size theRedpart (theDruleFork c2e582.1.size).1
      (theDruleFork c2e582.1.size).2 c2e582 = true := by
  decide +kernel

/-- Cut subtree 583 of a hubcap search of the hub size 9 presentation. -/
def c2e583 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .left])

theorem c2e583_ok :
    c2At c2e583.1.size theRedpart (theDruleFork c2e583.1.size).1
      (theDruleFork c2e583.1.size).2 c2e583 = true := by
  decide +kernel

/-- Cut subtree 584 of a hubcap search of the hub size 9 presentation. -/
def c2e584 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .left])

theorem c2e584_ok :
    c2At c2e584.1.size theRedpart (theDruleFork c2e584.1.size).1
      (theDruleFork c2e584.1.size).2 c2e584 = true := by
  decide +kernel

/-- Cut subtree 585 of a hubcap search of the hub size 9 presentation. -/
def c2e585 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .left])

theorem c2e585_ok :
    c2At c2e585.1.size theRedpart (theDruleFork c2e585.1.size).1
      (theDruleFork c2e585.1.size).2 c2e585 = true := by
  decide +kernel

/-- Cut subtree 586 of a hubcap search of the hub size 9 presentation. -/
def c2e586 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .left])

theorem c2e586_ok :
    c2At c2e586.1.size theRedpart (theDruleFork c2e586.1.size).1
      (theDruleFork c2e586.1.size).2 c2e586 = true := by
  decide +kernel

/-- Cut subtree 587 of a hubcap search of the hub size 9 presentation. -/
def c2e587 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e587_ok :
    c2At c2e587.1.size theRedpart (theDruleFork c2e587.1.size).1
      (theDruleFork c2e587.1.size).2 c2e587 = true := by
  decide +kernel

/-- Cut subtree 588 of a hubcap search of the hub size 9 presentation. -/
def c2e588 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e588_ok :
    c2At c2e588.1.size theRedpart (theDruleFork c2e588.1.size).1
      (theDruleFork c2e588.1.size).2 c2e588 = true := by
  decide +kernel

/-- Cut subtree 589 of a hubcap search of the hub size 9 presentation. -/
def c2e589 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e589_ok :
    c2At c2e589.1.size theRedpart (theDruleFork c2e589.1.size).1
      (theDruleFork c2e589.1.size).2 c2e589 = true := by
  decide +kernel

/-- Cut subtree 590 of a hubcap search of the hub size 9 presentation. -/
def c2e590 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e590_ok :
    c2At c2e590.1.size theRedpart (theDruleFork c2e590.1.size).1
      (theDruleFork c2e590.1.size).2 c2e590 = true := by
  decide +kernel

/-- Cut subtree 591 of a hubcap search of the hub size 9 presentation. -/
def c2e591 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e591_ok :
    c2At c2e591.1.size theRedpart (theDruleFork c2e591.1.size).1
      (theDruleFork c2e591.1.size).2 c2e591 = true := by
  decide +kernel

/-- Cut subtree 592 of a hubcap search of the hub size 9 presentation. -/
def c2e592 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e592_ok :
    c2At c2e592.1.size theRedpart (theDruleFork c2e592.1.size).1
      (theDruleFork c2e592.1.size).2 c2e592 = true := by
  decide +kernel

/-- Cut subtree 593 of a hubcap search of the hub size 9 presentation. -/
def c2e593 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e593_ok :
    c2At c2e593.1.size theRedpart (theDruleFork c2e593.1.size).1
      (theDruleFork c2e593.1.size).2 c2e593 = true := by
  decide +kernel

/-- Cut subtree 594 of a hubcap search of the hub size 9 presentation. -/
def c2e594 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e594_ok :
    c2At c2e594.1.size theRedpart (theDruleFork c2e594.1.size).1
      (theDruleFork c2e594.1.size).2 c2e594 = true := by
  decide +kernel

/-- Cut subtree 595 of a hubcap search of the hub size 9 presentation. -/
def c2e595 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e595_ok :
    c2At c2e595.1.size theRedpart (theDruleFork c2e595.1.size).1
      (theDruleFork c2e595.1.size).2 c2e595 = true := by
  decide +kernel

/-- Cut subtree 596 of a hubcap search of the hub size 9 presentation. -/
def c2e596 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e596_ok :
    c2At c2e596.1.size theRedpart (theDruleFork c2e596.1.size).1
      (theDruleFork c2e596.1.size).2 c2e596 = true := by
  decide +kernel

/-- Cut subtree 597 of a hubcap search of the hub size 9 presentation. -/
def c2e597 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .left])

theorem c2e597_ok :
    c2At c2e597.1.size theRedpart (theDruleFork c2e597.1.size).1
      (theDruleFork c2e597.1.size).2 c2e597 = true := by
  decide +kernel

/-- Cut subtree 598 of a hubcap search of the hub size 9 presentation. -/
def c2e598 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e598_ok :
    c2At c2e598.1.size theRedpart (theDruleFork c2e598.1.size).1
      (theDruleFork c2e598.1.size).2 c2e598 = true := by
  decide +kernel

/-- Cut subtree 599 of a hubcap search of the hub size 9 presentation. -/
def c2e599 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e599_ok :
    c2At c2e599.1.size theRedpart (theDruleFork c2e599.1.size).1
      (theDruleFork c2e599.1.size).2 c2e599 = true := by
  decide +kernel

/-- Cut subtree 600 of a hubcap search of the hub size 9 presentation. -/
def c2e600 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e600_ok :
    c2At c2e600.1.size theRedpart (theDruleFork c2e600.1.size).1
      (theDruleFork c2e600.1.size).2 c2e600 = true := by
  decide +kernel

/-- Cut subtree 601 of a hubcap search of the hub size 9 presentation. -/
def c2e601 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e601_ok :
    c2At c2e601.1.size theRedpart (theDruleFork c2e601.1.size).1
      (theDruleFork c2e601.1.size).2 c2e601 = true := by
  decide +kernel

/-- Cut subtree 602 of a hubcap search of the hub size 9 presentation. -/
def c2e602 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e602_ok :
    c2At c2e602.1.size theRedpart (theDruleFork c2e602.1.size).1
      (theDruleFork c2e602.1.size).2 c2e602 = true := by
  decide +kernel

/-- Cut subtree 603 of a hubcap search of the hub size 9 presentation. -/
def c2e603 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e603_ok :
    c2At c2e603.1.size theRedpart (theDruleFork c2e603.1.size).1
      (theDruleFork c2e603.1.size).2 c2e603 = true := by
  decide +kernel

/-- Cut subtree 604 of a hubcap search of the hub size 9 presentation. -/
def c2e604 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e604_ok :
    c2At c2e604.1.size theRedpart (theDruleFork c2e604.1.size).1
      (theDruleFork c2e604.1.size).2 c2e604 = true := by
  decide +kernel

/-- Cut subtree 605 of a hubcap search of the hub size 9 presentation. -/
def c2e605 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e605_ok :
    c2At c2e605.1.size theRedpart (theDruleFork c2e605.1.size).1
      (theDruleFork c2e605.1.size).2 c2e605 = true := by
  decide +kernel

/-- Cut subtree 606 of a hubcap search of the hub size 9 presentation. -/
def c2e606 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e606_ok :
    c2At c2e606.1.size theRedpart (theDruleFork c2e606.1.size).1
      (theDruleFork c2e606.1.size).2 c2e606 = true := by
  decide +kernel

/-- Cut subtree 607 of a hubcap search of the hub size 9 presentation. -/
def c2e607 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e607_ok :
    c2At c2e607.1.size theRedpart (theDruleFork c2e607.1.size).1
      (theDruleFork c2e607.1.size).2 c2e607 = true := by
  decide +kernel

/-- Cut subtree 608 of a hubcap search of the hub size 9 presentation. -/
def c2e608 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e608_ok :
    c2At c2e608.1.size theRedpart (theDruleFork c2e608.1.size).1
      (theDruleFork c2e608.1.size).2 c2e608 = true := by
  decide +kernel

/-- Cut subtree 609 of a hubcap search of the hub size 9 presentation. -/
def c2e609 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59 (.cons .pr57 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 .nil))))))))), 7,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right])

theorem c2e609_ok :
    c2At c2e609.1.size theRedpart (theDruleFork c2e609.1.size).1
      (theDruleFork c2e609.1.size).2 c2e609 = true := by
  decide +kernel

/-- The cut subtrees of part 8. -/
def cut8Entries : List (Part × ℕ × ℤ × List C2Dir) :=
  [c2e551, c2e552, c2e553, c2e554, c2e555, c2e556, c2e557, c2e558, c2e559, c2e560, c2e561, c2e562,
    c2e563, c2e564, c2e565, c2e566, c2e567, c2e568, c2e569, c2e570, c2e571, c2e572, c2e573, c2e574,
    c2e575, c2e576, c2e577, c2e578, c2e579, c2e580, c2e581, c2e582, c2e583, c2e584, c2e585, c2e586,
    c2e587, c2e588, c2e589, c2e590, c2e591, c2e592, c2e593, c2e594, c2e595, c2e596, c2e597, c2e598,
    c2e599, c2e600, c2e601, c2e602, c2e603, c2e604, c2e605, c2e606, c2e607, c2e608, c2e609]

theorem cut8Entries_ok : ∀ e ∈ cut8Entries,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
  refine List.forall_mem_cons.2 ⟨c2e551_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e552_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e553_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e554_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e555_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e556_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e557_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e558_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e559_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e560_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e561_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e562_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e563_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e564_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e565_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e566_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e567_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e568_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e569_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e570_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e571_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e572_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e573_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e574_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e575_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e576_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e577_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e578_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e579_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e580_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e581_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e582_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e583_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e584_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e585_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e586_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e587_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e588_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e589_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e590_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e591_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e592_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e593_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e594_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e595_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e596_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e597_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e598_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e599_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e600_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e601_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e602_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e603_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e604_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e605_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e606_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e607_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e608_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e609_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present9
