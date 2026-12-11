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
# Presentation for hub size 9, hubcap search part 5

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): subtrees of the discharging searches of heavy hubcaps of the presentation for
hub size 9, each checked by the kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Cut subtree 316 of a hubcap search of the hub size 9 presentation. -/
def c2e316 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right])

theorem c2e316_ok :
    c2At c2e316.1.size theRedpart (theDruleFork c2e316.1.size).1
      (theDruleFork c2e316.1.size).2 c2e316 = true := by
  decide +kernel

/-- Cut subtree 317 of a hubcap search of the hub size 9 presentation. -/
def c2e317 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.left])

theorem c2e317_ok :
    c2At c2e317.1.size theRedpart (theDruleFork c2e317.1.size).1
      (theDruleFork c2e317.1.size).2 c2e317 = true := by
  decide +kernel

/-- Cut subtree 318 of a hubcap search of the hub size 9 presentation. -/
def c2e318 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .left])

theorem c2e318_ok :
    c2At c2e318.1.size theRedpart (theDruleFork c2e318.1.size).1
      (theDruleFork c2e318.1.size).2 c2e318 = true := by
  decide +kernel

/-- Cut subtree 319 of a hubcap search of the hub size 9 presentation. -/
def c2e319 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .left])

theorem c2e319_ok :
    c2At c2e319.1.size theRedpart (theDruleFork c2e319.1.size).1
      (theDruleFork c2e319.1.size).2 c2e319 = true := by
  decide +kernel

/-- Cut subtree 320 of a hubcap search of the hub size 9 presentation. -/
def c2e320 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .left])

theorem c2e320_ok :
    c2At c2e320.1.size theRedpart (theDruleFork c2e320.1.size).1
      (theDruleFork c2e320.1.size).2 c2e320 = true := by
  decide +kernel

/-- Cut subtree 321 of a hubcap search of the hub size 9 presentation. -/
def c2e321 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .left])

theorem c2e321_ok :
    c2At c2e321.1.size theRedpart (theDruleFork c2e321.1.size).1
      (theDruleFork c2e321.1.size).2 c2e321 = true := by
  decide +kernel

/-- Cut subtree 322 of a hubcap search of the hub size 9 presentation. -/
def c2e322 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e322_ok :
    c2At c2e322.1.size theRedpart (theDruleFork c2e322.1.size).1
      (theDruleFork c2e322.1.size).2 c2e322 = true := by
  decide +kernel

/-- Cut subtree 323 of a hubcap search of the hub size 9 presentation. -/
def c2e323 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e323_ok :
    c2At c2e323.1.size theRedpart (theDruleFork c2e323.1.size).1
      (theDruleFork c2e323.1.size).2 c2e323 = true := by
  decide +kernel

/-- Cut subtree 324 of a hubcap search of the hub size 9 presentation. -/
def c2e324 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e324_ok :
    c2At c2e324.1.size theRedpart (theDruleFork c2e324.1.size).1
      (theDruleFork c2e324.1.size).2 c2e324 = true := by
  decide +kernel

/-- Cut subtree 325 of a hubcap search of the hub size 9 presentation. -/
def c2e325 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e325_ok :
    c2At c2e325.1.size theRedpart (theDruleFork c2e325.1.size).1
      (theDruleFork c2e325.1.size).2 c2e325 = true := by
  decide +kernel

/-- Cut subtree 326 of a hubcap search of the hub size 9 presentation. -/
def c2e326 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e326_ok :
    c2At c2e326.1.size theRedpart (theDruleFork c2e326.1.size).1
      (theDruleFork c2e326.1.size).2 c2e326 = true := by
  decide +kernel

/-- Cut subtree 327 of a hubcap search of the hub size 9 presentation. -/
def c2e327 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e327_ok :
    c2At c2e327.1.size theRedpart (theDruleFork c2e327.1.size).1
      (theDruleFork c2e327.1.size).2 c2e327 = true := by
  decide +kernel

/-- Cut subtree 328 of a hubcap search of the hub size 9 presentation. -/
def c2e328 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e328_ok :
    c2At c2e328.1.size theRedpart (theDruleFork c2e328.1.size).1
      (theDruleFork c2e328.1.size).2 c2e328 = true := by
  decide +kernel

/-- Cut subtree 329 of a hubcap search of the hub size 9 presentation. -/
def c2e329 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e329_ok :
    c2At c2e329.1.size theRedpart (theDruleFork c2e329.1.size).1
      (theDruleFork c2e329.1.size).2 c2e329 = true := by
  decide +kernel

/-- Cut subtree 330 of a hubcap search of the hub size 9 presentation. -/
def c2e330 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e330_ok :
    c2At c2e330.1.size theRedpart (theDruleFork c2e330.1.size).1
      (theDruleFork c2e330.1.size).2 c2e330 = true := by
  decide +kernel

/-- Cut subtree 331 of a hubcap search of the hub size 9 presentation. -/
def c2e331 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    (.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr69 .pr59 .nil))))))))), 6,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right])

theorem c2e331_ok :
    c2At c2e331.1.size theRedpart (theDruleFork c2e331.1.size).1
      (theDruleFork c2e331.1.size).2 c2e331 = true := by
  decide +kernel

/-- Cut subtree 332 of a hubcap search of the hub size 9 presentation. -/
def c2e332 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.left])

theorem c2e332_ok :
    c2At c2e332.1.size theRedpart (theDruleFork c2e332.1.size).1
      (theDruleFork c2e332.1.size).2 c2e332 = true := by
  decide +kernel

/-- Cut subtree 333 of a hubcap search of the hub size 9 presentation. -/
def c2e333 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .left])

theorem c2e333_ok :
    c2At c2e333.1.size theRedpart (theDruleFork c2e333.1.size).1
      (theDruleFork c2e333.1.size).2 c2e333 = true := by
  decide +kernel

/-- Cut subtree 334 of a hubcap search of the hub size 9 presentation. -/
def c2e334 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .left])

theorem c2e334_ok :
    c2At c2e334.1.size theRedpart (theDruleFork c2e334.1.size).1
      (theDruleFork c2e334.1.size).2 c2e334 = true := by
  decide +kernel

/-- Cut subtree 335 of a hubcap search of the hub size 9 presentation. -/
def c2e335 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .left])

theorem c2e335_ok :
    c2At c2e335.1.size theRedpart (theDruleFork c2e335.1.size).1
      (theDruleFork c2e335.1.size).2 c2e335 = true := by
  decide +kernel

/-- Cut subtree 336 of a hubcap search of the hub size 9 presentation. -/
def c2e336 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .left])

theorem c2e336_ok :
    c2At c2e336.1.size theRedpart (theDruleFork c2e336.1.size).1
      (theDruleFork c2e336.1.size).2 c2e336 = true := by
  decide +kernel

/-- Cut subtree 337 of a hubcap search of the hub size 9 presentation. -/
def c2e337 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e337_ok :
    c2At c2e337.1.size theRedpart (theDruleFork c2e337.1.size).1
      (theDruleFork c2e337.1.size).2 c2e337 = true := by
  decide +kernel

/-- Cut subtree 338 of a hubcap search of the hub size 9 presentation. -/
def c2e338 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e338_ok :
    c2At c2e338.1.size theRedpart (theDruleFork c2e338.1.size).1
      (theDruleFork c2e338.1.size).2 c2e338 = true := by
  decide +kernel

/-- Cut subtree 339 of a hubcap search of the hub size 9 presentation. -/
def c2e339 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e339_ok :
    c2At c2e339.1.size theRedpart (theDruleFork c2e339.1.size).1
      (theDruleFork c2e339.1.size).2 c2e339 = true := by
  decide +kernel

/-- Cut subtree 340 of a hubcap search of the hub size 9 presentation. -/
def c2e340 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e340_ok :
    c2At c2e340.1.size theRedpart (theDruleFork c2e340.1.size).1
      (theDruleFork c2e340.1.size).2 c2e340 = true := by
  decide +kernel

/-- Cut subtree 341 of a hubcap search of the hub size 9 presentation. -/
def c2e341 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e341_ok :
    c2At c2e341.1.size theRedpart (theDruleFork c2e341.1.size).1
      (theDruleFork c2e341.1.size).2 c2e341 = true := by
  decide +kernel

/-- Cut subtree 342 of a hubcap search of the hub size 9 presentation. -/
def c2e342 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e342_ok :
    c2At c2e342.1.size theRedpart (theDruleFork c2e342.1.size).1
      (theDruleFork c2e342.1.size).2 c2e342 = true := by
  decide +kernel

/-- Cut subtree 343 of a hubcap search of the hub size 9 presentation. -/
def c2e343 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e343_ok :
    c2At c2e343.1.size theRedpart (theDruleFork c2e343.1.size).1
      (theDruleFork c2e343.1.size).2 c2e343 = true := by
  decide +kernel

/-- Cut subtree 344 of a hubcap search of the hub size 9 presentation. -/
def c2e344 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.left])

theorem c2e344_ok :
    c2At c2e344.1.size theRedpart (theDruleFork c2e344.1.size).1
      (theDruleFork c2e344.1.size).2 c2e344 = true := by
  decide +kernel

/-- Cut subtree 345 of a hubcap search of the hub size 9 presentation. -/
def c2e345 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .left])

theorem c2e345_ok :
    c2At c2e345.1.size theRedpart (theDruleFork c2e345.1.size).1
      (theDruleFork c2e345.1.size).2 c2e345 = true := by
  decide +kernel

/-- Cut subtree 346 of a hubcap search of the hub size 9 presentation. -/
def c2e346 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .left])

theorem c2e346_ok :
    c2At c2e346.1.size theRedpart (theDruleFork c2e346.1.size).1
      (theDruleFork c2e346.1.size).2 c2e346 = true := by
  decide +kernel

/-- Cut subtree 347 of a hubcap search of the hub size 9 presentation. -/
def c2e347 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .left])

theorem c2e347_ok :
    c2At c2e347.1.size theRedpart (theDruleFork c2e347.1.size).1
      (theDruleFork c2e347.1.size).2 c2e347 = true := by
  decide +kernel

/-- Cut subtree 348 of a hubcap search of the hub size 9 presentation. -/
def c2e348 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .left])

theorem c2e348_ok :
    c2At c2e348.1.size theRedpart (theDruleFork c2e348.1.size).1
      (theDruleFork c2e348.1.size).2 c2e348 = true := by
  decide +kernel

/-- Cut subtree 349 of a hubcap search of the hub size 9 presentation. -/
def c2e349 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .left])

theorem c2e349_ok :
    c2At c2e349.1.size theRedpart (theDruleFork c2e349.1.size).1
      (theDruleFork c2e349.1.size).2 c2e349 = true := by
  decide +kernel

/-- Cut subtree 350 of a hubcap search of the hub size 9 presentation. -/
def c2e350 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e350_ok :
    c2At c2e350.1.size theRedpart (theDruleFork c2e350.1.size).1
      (theDruleFork c2e350.1.size).2 c2e350 = true := by
  decide +kernel

/-- Cut subtree 351 of a hubcap search of the hub size 9 presentation. -/
def c2e351 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e351_ok :
    c2At c2e351.1.size theRedpart (theDruleFork c2e351.1.size).1
      (theDruleFork c2e351.1.size).2 c2e351 = true := by
  decide +kernel

/-- Cut subtree 352 of a hubcap search of the hub size 9 presentation. -/
def c2e352 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e352_ok :
    c2At c2e352.1.size theRedpart (theDruleFork c2e352.1.size).1
      (theDruleFork c2e352.1.size).2 c2e352 = true := by
  decide +kernel

/-- Cut subtree 353 of a hubcap search of the hub size 9 presentation. -/
def c2e353 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e353_ok :
    c2At c2e353.1.size theRedpart (theDruleFork c2e353.1.size).1
      (theDruleFork c2e353.1.size).2 c2e353 = true := by
  decide +kernel

/-- Cut subtree 354 of a hubcap search of the hub size 9 presentation. -/
def c2e354 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e354_ok :
    c2At c2e354.1.size theRedpart (theDruleFork c2e354.1.size).1
      (theDruleFork c2e354.1.size).2 c2e354 = true := by
  decide +kernel

/-- Cut subtree 355 of a hubcap search of the hub size 9 presentation. -/
def c2e355 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 (.cons .pr55 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e355_ok :
    c2At c2e355.1.size theRedpart (theDruleFork c2e355.1.size).1
      (theDruleFork c2e355.1.size).2 c2e355 = true := by
  decide +kernel

/-- Cut subtree 356 of a hubcap search of the hub size 9 presentation. -/
def c2e356 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.left])

theorem c2e356_ok :
    c2At c2e356.1.size theRedpart (theDruleFork c2e356.1.size).1
      (theDruleFork c2e356.1.size).2 c2e356 = true := by
  decide +kernel

/-- Cut subtree 357 of a hubcap search of the hub size 9 presentation. -/
def c2e357 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .left])

theorem c2e357_ok :
    c2At c2e357.1.size theRedpart (theDruleFork c2e357.1.size).1
      (theDruleFork c2e357.1.size).2 c2e357 = true := by
  decide +kernel

/-- Cut subtree 358 of a hubcap search of the hub size 9 presentation. -/
def c2e358 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .left])

theorem c2e358_ok :
    c2At c2e358.1.size theRedpart (theDruleFork c2e358.1.size).1
      (theDruleFork c2e358.1.size).2 c2e358 = true := by
  decide +kernel

/-- Cut subtree 359 of a hubcap search of the hub size 9 presentation. -/
def c2e359 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .left])

theorem c2e359_ok :
    c2At c2e359.1.size theRedpart (theDruleFork c2e359.1.size).1
      (theDruleFork c2e359.1.size).2 c2e359 = true := by
  decide +kernel

/-- Cut subtree 360 of a hubcap search of the hub size 9 presentation. -/
def c2e360 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .left])

theorem c2e360_ok :
    c2At c2e360.1.size theRedpart (theDruleFork c2e360.1.size).1
      (theDruleFork c2e360.1.size).2 c2e360 = true := by
  decide +kernel

/-- Cut subtree 361 of a hubcap search of the hub size 9 presentation. -/
def c2e361 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .left])

theorem c2e361_ok :
    c2At c2e361.1.size theRedpart (theDruleFork c2e361.1.size).1
      (theDruleFork c2e361.1.size).2 c2e361 = true := by
  decide +kernel

/-- Cut subtree 362 of a hubcap search of the hub size 9 presentation. -/
def c2e362 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e362_ok :
    c2At c2e362.1.size theRedpart (theDruleFork c2e362.1.size).1
      (theDruleFork c2e362.1.size).2 c2e362 = true := by
  decide +kernel

/-- Cut subtree 363 of a hubcap search of the hub size 9 presentation. -/
def c2e363 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e363_ok :
    c2At c2e363.1.size theRedpart (theDruleFork c2e363.1.size).1
      (theDruleFork c2e363.1.size).2 c2e363 = true := by
  decide +kernel

/-- Cut subtree 364 of a hubcap search of the hub size 9 presentation. -/
def c2e364 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e364_ok :
    c2At c2e364.1.size theRedpart (theDruleFork c2e364.1.size).1
      (theDruleFork c2e364.1.size).2 c2e364 = true := by
  decide +kernel

/-- Cut subtree 365 of a hubcap search of the hub size 9 presentation. -/
def c2e365 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e365_ok :
    c2At c2e365.1.size theRedpart (theDruleFork c2e365.1.size).1
      (theDruleFork c2e365.1.size).2 c2e365 = true := by
  decide +kernel

/-- Cut subtree 366 of a hubcap search of the hub size 9 presentation. -/
def c2e366 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e366_ok :
    c2At c2e366.1.size theRedpart (theDruleFork c2e366.1.size).1
      (theDruleFork c2e366.1.size).2 c2e366 = true := by
  decide +kernel

/-- Cut subtree 367 of a hubcap search of the hub size 9 presentation. -/
def c2e367 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e367_ok :
    c2At c2e367.1.size theRedpart (theDruleFork c2e367.1.size).1
      (theDruleFork c2e367.1.size).2 c2e367 = true := by
  decide +kernel

/-- Cut subtree 368 of a hubcap search of the hub size 9 presentation. -/
def c2e368 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e368_ok :
    c2At c2e368.1.size theRedpart (theDruleFork c2e368.1.size).1
      (theDruleFork c2e368.1.size).2 c2e368 = true := by
  decide +kernel

/-- Cut subtree 369 of a hubcap search of the hub size 9 presentation. -/
def c2e369 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e369_ok :
    c2At c2e369.1.size theRedpart (theDruleFork c2e369.1.size).1
      (theDruleFork c2e369.1.size).2 c2e369 = true := by
  decide +kernel

/-- Cut subtree 370 of a hubcap search of the hub size 9 presentation. -/
def c2e370 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e370_ok :
    c2At c2e370.1.size theRedpart (theDruleFork c2e370.1.size).1
      (theDruleFork c2e370.1.size).2 c2e370 = true := by
  decide +kernel

/-- Cut subtree 371 of a hubcap search of the hub size 9 presentation. -/
def c2e371 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .left])

theorem c2e371_ok :
    c2At c2e371.1.size theRedpart (theDruleFork c2e371.1.size).1
      (theDruleFork c2e371.1.size).2 c2e371 = true := by
  decide +kernel

/-- Cut subtree 372 of a hubcap search of the hub size 9 presentation. -/
def c2e372 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e372_ok :
    c2At c2e372.1.size theRedpart (theDruleFork c2e372.1.size).1
      (theDruleFork c2e372.1.size).2 c2e372 = true := by
  decide +kernel

/-- Cut subtree 373 of a hubcap search of the hub size 9 presentation. -/
def c2e373 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e373_ok :
    c2At c2e373.1.size theRedpart (theDruleFork c2e373.1.size).1
      (theDruleFork c2e373.1.size).2 c2e373 = true := by
  decide +kernel

/-- Cut subtree 374 of a hubcap search of the hub size 9 presentation. -/
def c2e374 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e374_ok :
    c2At c2e374.1.size theRedpart (theDruleFork c2e374.1.size).1
      (theDruleFork c2e374.1.size).2 c2e374 = true := by
  decide +kernel

/-- Cut subtree 375 of a hubcap search of the hub size 9 presentation. -/
def c2e375 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e375_ok :
    c2At c2e375.1.size theRedpart (theDruleFork c2e375.1.size).1
      (theDruleFork c2e375.1.size).2 c2e375 = true := by
  decide +kernel

/-- Cut subtree 376 of a hubcap search of the hub size 9 presentation. -/
def c2e376 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e376_ok :
    c2At c2e376.1.size theRedpart (theDruleFork c2e376.1.size).1
      (theDruleFork c2e376.1.size).2 c2e376 = true := by
  decide +kernel

/-- Cut subtree 377 of a hubcap search of the hub size 9 presentation. -/
def c2e377 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    9, [.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e377_ok :
    c2At c2e377.1.size theRedpart (theDruleFork c2e377.1.size).1
      (theDruleFork c2e377.1.size).2 c2e377 = true := by
  decide +kernel

/-- Cut subtree 378 of a hubcap search of the hub size 9 presentation. -/
def c2e378 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 .nil))))))))), 1,
    6, [.left])

theorem c2e378_ok :
    c2At c2e378.1.size theRedpart (theDruleFork c2e378.1.size).1
      (theDruleFork c2e378.1.size).2 c2e378 = true := by
  decide +kernel

/-- Cut subtree 379 of a hubcap search of the hub size 9 presentation. -/
def c2e379 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 .nil))))))))), 1,
    6, [.right, .left])

theorem c2e379_ok :
    c2At c2e379.1.size theRedpart (theDruleFork c2e379.1.size).1
      (theDruleFork c2e379.1.size).2 c2e379 = true := by
  decide +kernel

/-- Cut subtree 380 of a hubcap search of the hub size 9 presentation. -/
def c2e380 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 .nil))))))))), 1,
    6, [.right, .right, .left])

theorem c2e380_ok :
    c2At c2e380.1.size theRedpart (theDruleFork c2e380.1.size).1
      (theDruleFork c2e380.1.size).2 c2e380 = true := by
  decide +kernel

/-- Cut subtree 381 of a hubcap search of the hub size 9 presentation. -/
def c2e381 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 .nil))))))))), 1,
    6, [.right, .right, .right, .left])

theorem c2e381_ok :
    c2At c2e381.1.size theRedpart (theDruleFork c2e381.1.size).1
      (theDruleFork c2e381.1.size).2 c2e381 = true := by
  decide +kernel

/-- Cut subtree 382 of a hubcap search of the hub size 9 presentation. -/
def c2e382 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 .nil))))))))), 1,
    6, [.right, .right, .right, .right, .left])

theorem c2e382_ok :
    c2At c2e382.1.size theRedpart (theDruleFork c2e382.1.size).1
      (theDruleFork c2e382.1.size).2 c2e382 = true := by
  decide +kernel

/-- Cut subtree 383 of a hubcap search of the hub size 9 presentation. -/
def c2e383 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 .nil))))))))), 1,
    6, [.right, .right, .right, .right, .right, .left])

theorem c2e383_ok :
    c2At c2e383.1.size theRedpart (theDruleFork c2e383.1.size).1
      (theDruleFork c2e383.1.size).2 c2e383 = true := by
  decide +kernel

/-- Cut subtree 384 of a hubcap search of the hub size 9 presentation. -/
def c2e384 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr59 .pr59 (.cons .pr69 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr55 .pr59 (.cons .pr99 .pr59 .nil))))))))), 1,
    6, [.right, .right, .right, .right, .right, .right])

theorem c2e384_ok :
    c2At c2e384.1.size theRedpart (theDruleFork c2e384.1.size).1
      (theDruleFork c2e384.1.size).2 c2e384 = true := by
  decide +kernel

/-- Cut subtree 385 of a hubcap search of the hub size 9 presentation. -/
def c2e385 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.left])

theorem c2e385_ok :
    c2At c2e385.1.size theRedpart (theDruleFork c2e385.1.size).1
      (theDruleFork c2e385.1.size).2 c2e385 = true := by
  decide +kernel

/-- Cut subtree 386 of a hubcap search of the hub size 9 presentation. -/
def c2e386 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .left])

theorem c2e386_ok :
    c2At c2e386.1.size theRedpart (theDruleFork c2e386.1.size).1
      (theDruleFork c2e386.1.size).2 c2e386 = true := by
  decide +kernel

/-- Cut subtree 387 of a hubcap search of the hub size 9 presentation. -/
def c2e387 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .left])

theorem c2e387_ok :
    c2At c2e387.1.size theRedpart (theDruleFork c2e387.1.size).1
      (theDruleFork c2e387.1.size).2 c2e387 = true := by
  decide +kernel

/-- Cut subtree 388 of a hubcap search of the hub size 9 presentation. -/
def c2e388 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr68 .pr59
    (.cons .pr57 .pr59 (.cons .pr99 .pr59 (.cons .pr57 .pr59 (.cons .pr69 .pr59 .nil))))))))), 2,
    8, [.right, .right, .right, .left])

theorem c2e388_ok :
    c2At c2e388.1.size theRedpart (theDruleFork c2e388.1.size).1
      (theDruleFork c2e388.1.size).2 c2e388 = true := by
  decide +kernel

/-- The cut subtrees of part 5. -/
def cut5Entries : List (Part × ℕ × ℤ × List C2Dir) :=
  [c2e316, c2e317, c2e318, c2e319, c2e320, c2e321, c2e322, c2e323, c2e324, c2e325, c2e326, c2e327,
    c2e328, c2e329, c2e330, c2e331, c2e332, c2e333, c2e334, c2e335, c2e336, c2e337, c2e338, c2e339,
    c2e340, c2e341, c2e342, c2e343, c2e344, c2e345, c2e346, c2e347, c2e348, c2e349, c2e350, c2e351,
    c2e352, c2e353, c2e354, c2e355, c2e356, c2e357, c2e358, c2e359, c2e360, c2e361, c2e362, c2e363,
    c2e364, c2e365, c2e366, c2e367, c2e368, c2e369, c2e370, c2e371, c2e372, c2e373, c2e374, c2e375,
    c2e376, c2e377, c2e378, c2e379, c2e380, c2e381, c2e382, c2e383, c2e384, c2e385, c2e386, c2e387,
    c2e388]

theorem cut5Entries_ok : ∀ e ∈ cut5Entries,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
  refine List.forall_mem_cons.2 ⟨c2e316_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e317_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e318_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e319_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e320_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e321_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e322_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e323_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e324_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e325_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e326_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e327_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e328_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e329_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e330_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e331_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e332_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e333_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e334_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e335_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e336_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e337_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e338_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e339_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e340_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e341_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e342_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e343_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e344_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e345_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e346_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e347_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e348_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e349_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e350_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e351_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e352_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e353_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e354_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e355_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e356_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e357_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e358_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e359_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e360_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e361_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e362_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e363_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e364_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e365_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e366_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e367_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e368_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e369_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e370_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e371_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e372_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e373_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e374_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e375_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e376_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e377_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e378_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e379_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e380_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e381_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e382_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e383_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e384_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e385_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e386_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e387_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e388_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present9
