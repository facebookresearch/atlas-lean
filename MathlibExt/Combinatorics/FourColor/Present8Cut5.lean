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
# Presentation for hub size 8, hubcap search part 5

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the discharging searches of heavy hubcaps of the presentation for
hub size 8, each checked by the kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Cut subtree 340 of a hubcap search of the hub size 8 presentation. -/
def c2e340 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e340_ok :
    c2At c2e340.1.size theRedpart (theDruleFork c2e340.1.size).1
      (theDruleFork c2e340.1.size).2 c2e340 = true := by
  decide +kernel

/-- Cut subtree 341 of a hubcap search of the hub size 8 presentation. -/
def c2e341 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.left])

theorem c2e341_ok :
    c2At c2e341.1.size theRedpart (theDruleFork c2e341.1.size).1
      (theDruleFork c2e341.1.size).2 c2e341 = true := by
  decide +kernel

/-- Cut subtree 342 of a hubcap search of the hub size 8 presentation. -/
def c2e342 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .left])

theorem c2e342_ok :
    c2At c2e342.1.size theRedpart (theDruleFork c2e342.1.size).1
      (theDruleFork c2e342.1.size).2 c2e342 = true := by
  decide +kernel

/-- Cut subtree 343 of a hubcap search of the hub size 8 presentation. -/
def c2e343 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e343_ok :
    c2At c2e343.1.size theRedpart (theDruleFork c2e343.1.size).1
      (theDruleFork c2e343.1.size).2 c2e343 = true := by
  decide +kernel

/-- Cut subtree 344 of a hubcap search of the hub size 8 presentation. -/
def c2e344 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e344_ok :
    c2At c2e344.1.size theRedpart (theDruleFork c2e344.1.size).1
      (theDruleFork c2e344.1.size).2 c2e344 = true := by
  decide +kernel

/-- Cut subtree 345 of a hubcap search of the hub size 8 presentation. -/
def c2e345 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e345_ok :
    c2At c2e345.1.size theRedpart (theDruleFork c2e345.1.size).1
      (theDruleFork c2e345.1.size).2 c2e345 = true := by
  decide +kernel

/-- Cut subtree 346 of a hubcap search of the hub size 8 presentation. -/
def c2e346 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e346_ok :
    c2At c2e346.1.size theRedpart (theDruleFork c2e346.1.size).1
      (theDruleFork c2e346.1.size).2 c2e346 = true := by
  decide +kernel

/-- Cut subtree 347 of a hubcap search of the hub size 8 presentation. -/
def c2e347 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e347_ok :
    c2At c2e347.1.size theRedpart (theDruleFork c2e347.1.size).1
      (theDruleFork c2e347.1.size).2 c2e347 = true := by
  decide +kernel

/-- Cut subtree 348 of a hubcap search of the hub size 8 presentation. -/
def c2e348 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e348_ok :
    c2At c2e348.1.size theRedpart (theDruleFork c2e348.1.size).1
      (theDruleFork c2e348.1.size).2 c2e348 = true := by
  decide +kernel

/-- Cut subtree 349 of a hubcap search of the hub size 8 presentation. -/
def c2e349 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e349_ok :
    c2At c2e349.1.size theRedpart (theDruleFork c2e349.1.size).1
      (theDruleFork c2e349.1.size).2 c2e349 = true := by
  decide +kernel

/-- Cut subtree 350 of a hubcap search of the hub size 8 presentation. -/
def c2e350 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e350_ok :
    c2At c2e350.1.size theRedpart (theDruleFork c2e350.1.size).1
      (theDruleFork c2e350.1.size).2 c2e350 = true := by
  decide +kernel

/-- Cut subtree 351 of a hubcap search of the hub size 8 presentation. -/
def c2e351 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e351_ok :
    c2At c2e351.1.size theRedpart (theDruleFork c2e351.1.size).1
      (theDruleFork c2e351.1.size).2 c2e351 = true := by
  decide +kernel

/-- Cut subtree 352 of a hubcap search of the hub size 8 presentation. -/
def c2e352 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e352_ok :
    c2At c2e352.1.size theRedpart (theDruleFork c2e352.1.size).1
      (theDruleFork c2e352.1.size).2 c2e352 = true := by
  decide +kernel

/-- Cut subtree 353 of a hubcap search of the hub size 8 presentation. -/
def c2e353 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e353_ok :
    c2At c2e353.1.size theRedpart (theDruleFork c2e353.1.size).1
      (theDruleFork c2e353.1.size).2 c2e353 = true := by
  decide +kernel

/-- Cut subtree 354 of a hubcap search of the hub size 8 presentation. -/
def c2e354 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr69 (.cons .pr77 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e354_ok :
    c2At c2e354.1.size theRedpart (theDruleFork c2e354.1.size).1
      (theDruleFork c2e354.1.size).2 c2e354 = true := by
  decide +kernel

/-- Cut subtree 355 of a hubcap search of the hub size 8 presentation. -/
def c2e355 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.left])

theorem c2e355_ok :
    c2At c2e355.1.size theRedpart (theDruleFork c2e355.1.size).1
      (theDruleFork c2e355.1.size).2 c2e355 = true := by
  decide +kernel

/-- Cut subtree 356 of a hubcap search of the hub size 8 presentation. -/
def c2e356 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .left])

theorem c2e356_ok :
    c2At c2e356.1.size theRedpart (theDruleFork c2e356.1.size).1
      (theDruleFork c2e356.1.size).2 c2e356 = true := by
  decide +kernel

/-- Cut subtree 357 of a hubcap search of the hub size 8 presentation. -/
def c2e357 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e357_ok :
    c2At c2e357.1.size theRedpart (theDruleFork c2e357.1.size).1
      (theDruleFork c2e357.1.size).2 c2e357 = true := by
  decide +kernel

/-- Cut subtree 358 of a hubcap search of the hub size 8 presentation. -/
def c2e358 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e358_ok :
    c2At c2e358.1.size theRedpart (theDruleFork c2e358.1.size).1
      (theDruleFork c2e358.1.size).2 c2e358 = true := by
  decide +kernel

/-- Cut subtree 359 of a hubcap search of the hub size 8 presentation. -/
def c2e359 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e359_ok :
    c2At c2e359.1.size theRedpart (theDruleFork c2e359.1.size).1
      (theDruleFork c2e359.1.size).2 c2e359 = true := by
  decide +kernel

/-- Cut subtree 360 of a hubcap search of the hub size 8 presentation. -/
def c2e360 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e360_ok :
    c2At c2e360.1.size theRedpart (theDruleFork c2e360.1.size).1
      (theDruleFork c2e360.1.size).2 c2e360 = true := by
  decide +kernel

/-- Cut subtree 361 of a hubcap search of the hub size 8 presentation. -/
def c2e361 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e361_ok :
    c2At c2e361.1.size theRedpart (theDruleFork c2e361.1.size).1
      (theDruleFork c2e361.1.size).2 c2e361 = true := by
  decide +kernel

/-- Cut subtree 362 of a hubcap search of the hub size 8 presentation. -/
def c2e362 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e362_ok :
    c2At c2e362.1.size theRedpart (theDruleFork c2e362.1.size).1
      (theDruleFork c2e362.1.size).2 c2e362 = true := by
  decide +kernel

/-- Cut subtree 363 of a hubcap search of the hub size 8 presentation. -/
def c2e363 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e363_ok :
    c2At c2e363.1.size theRedpart (theDruleFork c2e363.1.size).1
      (theDruleFork c2e363.1.size).2 c2e363 = true := by
  decide +kernel

/-- Cut subtree 364 of a hubcap search of the hub size 8 presentation. -/
def c2e364 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e364_ok :
    c2At c2e364.1.size theRedpart (theDruleFork c2e364.1.size).1
      (theDruleFork c2e364.1.size).2 c2e364 = true := by
  decide +kernel

/-- Cut subtree 365 of a hubcap search of the hub size 8 presentation. -/
def c2e365 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e365_ok :
    c2At c2e365.1.size theRedpart (theDruleFork c2e365.1.size).1
      (theDruleFork c2e365.1.size).2 c2e365 = true := by
  decide +kernel

/-- Cut subtree 366 of a hubcap search of the hub size 8 presentation. -/
def c2e366 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e366_ok :
    c2At c2e366.1.size theRedpart (theDruleFork c2e366.1.size).1
      (theDruleFork c2e366.1.size).2 c2e366 = true := by
  decide +kernel

/-- Cut subtree 367 of a hubcap search of the hub size 8 presentation. -/
def c2e367 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e367_ok :
    c2At c2e367.1.size theRedpart (theDruleFork c2e367.1.size).1
      (theDruleFork c2e367.1.size).2 c2e367 = true := by
  decide +kernel

/-- Cut subtree 368 of a hubcap search of the hub size 8 presentation. -/
def c2e368 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e368_ok :
    c2At c2e368.1.size theRedpart (theDruleFork c2e368.1.size).1
      (theDruleFork c2e368.1.size).2 c2e368 = true := by
  decide +kernel

/-- Cut subtree 369 of a hubcap search of the hub size 8 presentation. -/
def c2e369 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.left])

theorem c2e369_ok :
    c2At c2e369.1.size theRedpart (theDruleFork c2e369.1.size).1
      (theDruleFork c2e369.1.size).2 c2e369 = true := by
  decide +kernel

/-- Cut subtree 370 of a hubcap search of the hub size 8 presentation. -/
def c2e370 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .left])

theorem c2e370_ok :
    c2At c2e370.1.size theRedpart (theDruleFork c2e370.1.size).1
      (theDruleFork c2e370.1.size).2 c2e370 = true := by
  decide +kernel

/-- Cut subtree 371 of a hubcap search of the hub size 8 presentation. -/
def c2e371 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e371_ok :
    c2At c2e371.1.size theRedpart (theDruleFork c2e371.1.size).1
      (theDruleFork c2e371.1.size).2 c2e371 = true := by
  decide +kernel

/-- Cut subtree 372 of a hubcap search of the hub size 8 presentation. -/
def c2e372 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e372_ok :
    c2At c2e372.1.size theRedpart (theDruleFork c2e372.1.size).1
      (theDruleFork c2e372.1.size).2 c2e372 = true := by
  decide +kernel

/-- Cut subtree 373 of a hubcap search of the hub size 8 presentation. -/
def c2e373 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e373_ok :
    c2At c2e373.1.size theRedpart (theDruleFork c2e373.1.size).1
      (theDruleFork c2e373.1.size).2 c2e373 = true := by
  decide +kernel

/-- Cut subtree 374 of a hubcap search of the hub size 8 presentation. -/
def c2e374 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e374_ok :
    c2At c2e374.1.size theRedpart (theDruleFork c2e374.1.size).1
      (theDruleFork c2e374.1.size).2 c2e374 = true := by
  decide +kernel

/-- Cut subtree 375 of a hubcap search of the hub size 8 presentation. -/
def c2e375 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e375_ok :
    c2At c2e375.1.size theRedpart (theDruleFork c2e375.1.size).1
      (theDruleFork c2e375.1.size).2 c2e375 = true := by
  decide +kernel

/-- Cut subtree 376 of a hubcap search of the hub size 8 presentation. -/
def c2e376 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e376_ok :
    c2At c2e376.1.size theRedpart (theDruleFork c2e376.1.size).1
      (theDruleFork c2e376.1.size).2 c2e376 = true := by
  decide +kernel

/-- Cut subtree 377 of a hubcap search of the hub size 8 presentation. -/
def c2e377 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e377_ok :
    c2At c2e377.1.size theRedpart (theDruleFork c2e377.1.size).1
      (theDruleFork c2e377.1.size).2 c2e377 = true := by
  decide +kernel

/-- Cut subtree 378 of a hubcap search of the hub size 8 presentation. -/
def c2e378 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e378_ok :
    c2At c2e378.1.size theRedpart (theDruleFork c2e378.1.size).1
      (theDruleFork c2e378.1.size).2 c2e378 = true := by
  decide +kernel

/-- Cut subtree 379 of a hubcap search of the hub size 8 presentation. -/
def c2e379 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e379_ok :
    c2At c2e379.1.size theRedpart (theDruleFork c2e379.1.size).1
      (theDruleFork c2e379.1.size).2 c2e379 = true := by
  decide +kernel

/-- Cut subtree 380 of a hubcap search of the hub size 8 presentation. -/
def c2e380 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e380_ok :
    c2At c2e380.1.size theRedpart (theDruleFork c2e380.1.size).1
      (theDruleFork c2e380.1.size).2 c2e380 = true := by
  decide +kernel

/-- Cut subtree 381 of a hubcap search of the hub size 8 presentation. -/
def c2e381 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e381_ok :
    c2At c2e381.1.size theRedpart (theDruleFork c2e381.1.size).1
      (theDruleFork c2e381.1.size).2 c2e381 = true := by
  decide +kernel

/-- Cut subtree 382 of a hubcap search of the hub size 8 presentation. -/
def c2e382 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr55 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr55 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e382_ok :
    c2At c2e382.1.size theRedpart (theDruleFork c2e382.1.size).1
      (theDruleFork c2e382.1.size).2 c2e382 = true := by
  decide +kernel

/-- Cut subtree 383 of a hubcap search of the hub size 8 presentation. -/
def c2e383 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))), 2, 4, [.left])

theorem c2e383_ok :
    c2At c2e383.1.size theRedpart (theDruleFork c2e383.1.size).1
      (theDruleFork c2e383.1.size).2 c2e383 = true := by
  decide +kernel

/-- Cut subtree 384 of a hubcap search of the hub size 8 presentation. -/
def c2e384 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))), 2, 4, [.right, .left])

theorem c2e384_ok :
    c2At c2e384.1.size theRedpart (theDruleFork c2e384.1.size).1
      (theDruleFork c2e384.1.size).2 c2e384 = true := by
  decide +kernel

/-- Cut subtree 385 of a hubcap search of the hub size 8 presentation. -/
def c2e385 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr66 .pr59 (.cons .pr66 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr55 (.cons .pr55 .pr55 .nil)))))))), 2, 4, [.right, .right])

theorem c2e385_ok :
    c2At c2e385.1.size theRedpart (theDruleFork c2e385.1.size).1
      (theDruleFork c2e385.1.size).2 c2e385 = true := by
  decide +kernel

/-- Cut subtree 386 of a hubcap search of the hub size 8 presentation. -/
def c2e386 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr55 (.cons .pr66 .pr79 .nil)))))))), 2, 7, [.left])

theorem c2e386_ok :
    c2At c2e386.1.size theRedpart (theDruleFork c2e386.1.size).1
      (theDruleFork c2e386.1.size).2 c2e386 = true := by
  decide +kernel

/-- Cut subtree 387 of a hubcap search of the hub size 8 presentation. -/
def c2e387 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr69 (.cons .pr67 .pr59 (.cons .pr66 .pr56 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr55 (.cons .pr66 .pr79 .nil)))))))), 2, 7, [.right])

theorem c2e387_ok :
    c2At c2e387.1.size theRedpart (theDruleFork c2e387.1.size).1
      (theDruleFork c2e387.1.size).2 c2e387 = true := by
  decide +kernel

/-- The cut subtrees of part 5. -/
def cut5Entries : List (Part × ℕ × ℤ × List C2Dir) :=
  [c2e340, c2e341, c2e342, c2e343, c2e344, c2e345, c2e346, c2e347, c2e348, c2e349, c2e350, c2e351,
    c2e352, c2e353, c2e354, c2e355, c2e356, c2e357, c2e358, c2e359, c2e360, c2e361, c2e362, c2e363,
    c2e364, c2e365, c2e366, c2e367, c2e368, c2e369, c2e370, c2e371, c2e372, c2e373, c2e374, c2e375,
    c2e376, c2e377, c2e378, c2e379, c2e380, c2e381, c2e382, c2e383, c2e384, c2e385, c2e386, c2e387]

theorem cut5Entries_ok : ∀ e ∈ cut5Entries,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
