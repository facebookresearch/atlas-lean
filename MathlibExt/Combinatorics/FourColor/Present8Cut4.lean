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
# Presentation for hub size 8, hubcap search part 4

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the discharging searches of heavy hubcaps of the presentation for
hub size 8, each checked by the kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Cut subtree 244 of a hubcap search of the hub size 8 presentation. -/
def c2e244 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e244_ok :
    c2At c2e244.1.size theRedpart (theDruleFork c2e244.1.size).1
      (theDruleFork c2e244.1.size).2 c2e244 = true := by
  decide +kernel

/-- Cut subtree 245 of a hubcap search of the hub size 8 presentation. -/
def c2e245 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e245_ok :
    c2At c2e245.1.size theRedpart (theDruleFork c2e245.1.size).1
      (theDruleFork c2e245.1.size).2 c2e245 = true := by
  decide +kernel

/-- Cut subtree 246 of a hubcap search of the hub size 8 presentation. -/
def c2e246 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e246_ok :
    c2At c2e246.1.size theRedpart (theDruleFork c2e246.1.size).1
      (theDruleFork c2e246.1.size).2 c2e246 = true := by
  decide +kernel

/-- Cut subtree 247 of a hubcap search of the hub size 8 presentation. -/
def c2e247 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e247_ok :
    c2At c2e247.1.size theRedpart (theDruleFork c2e247.1.size).1
      (theDruleFork c2e247.1.size).2 c2e247 = true := by
  decide +kernel

/-- Cut subtree 248 of a hubcap search of the hub size 8 presentation. -/
def c2e248 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right])

theorem c2e248_ok :
    c2At c2e248.1.size theRedpart (theDruleFork c2e248.1.size).1
      (theDruleFork c2e248.1.size).2 c2e248 = true := by
  decide +kernel

/-- Cut subtree 249 of a hubcap search of the hub size 8 presentation. -/
def c2e249 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr56 (.cons6 .pr55 .pr69 (.cons .pr55 .pr69 .nil)))))))), 2, 6, [.left])

theorem c2e249_ok :
    c2At c2e249.1.size theRedpart (theDruleFork c2e249.1.size).1
      (theDruleFork c2e249.1.size).2 c2e249 = true := by
  decide +kernel

/-- Cut subtree 250 of a hubcap search of the hub size 8 presentation. -/
def c2e250 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr56 (.cons6 .pr55 .pr69 (.cons .pr55 .pr69 .nil)))))))), 2, 6, [.right, .left])

theorem c2e250_ok :
    c2At c2e250.1.size theRedpart (theDruleFork c2e250.1.size).1
      (theDruleFork c2e250.1.size).2 c2e250 = true := by
  decide +kernel

/-- Cut subtree 251 of a hubcap search of the hub size 8 presentation. -/
def c2e251 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr56 (.cons6 .pr55 .pr69 (.cons .pr55 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e251_ok :
    c2At c2e251.1.size theRedpart (theDruleFork c2e251.1.size).1
      (theDruleFork c2e251.1.size).2 c2e251 = true := by
  decide +kernel

/-- Cut subtree 252 of a hubcap search of the hub size 8 presentation. -/
def c2e252 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr56 (.cons6 .pr55 .pr69 (.cons .pr55 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e252_ok :
    c2At c2e252.1.size theRedpart (theDruleFork c2e252.1.size).1
      (theDruleFork c2e252.1.size).2 c2e252 = true := by
  decide +kernel

/-- Cut subtree 253 of a hubcap search of the hub size 8 presentation. -/
def c2e253 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr56 (.cons6 .pr55 .pr69 (.cons .pr55 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e253_ok :
    c2At c2e253.1.size theRedpart (theDruleFork c2e253.1.size).1
      (theDruleFork c2e253.1.size).2 c2e253 = true := by
  decide +kernel

/-- Cut subtree 254 of a hubcap search of the hub size 8 presentation. -/
def c2e254 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr56 (.cons6 .pr55 .pr69 (.cons .pr55 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e254_ok :
    c2At c2e254.1.size theRedpart (theDruleFork c2e254.1.size).1
      (theDruleFork c2e254.1.size).2 c2e254 = true := by
  decide +kernel

/-- Cut subtree 255 of a hubcap search of the hub size 8 presentation. -/
def c2e255 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr56 (.cons6 .pr55 .pr69 (.cons .pr55 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e255_ok :
    c2At c2e255.1.size theRedpart (theDruleFork c2e255.1.size).1
      (theDruleFork c2e255.1.size).2 c2e255 = true := by
  decide +kernel

/-- Cut subtree 256 of a hubcap search of the hub size 8 presentation. -/
def c2e256 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr56 (.cons6 .pr55 .pr69 (.cons .pr55 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right])

theorem c2e256_ok :
    c2At c2e256.1.size theRedpart (theDruleFork c2e256.1.size).1
      (theDruleFork c2e256.1.size).2 c2e256 = true := by
  decide +kernel

/-- Cut subtree 257 of a hubcap search of the hub size 8 presentation. -/
def c2e257 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.left])

theorem c2e257_ok :
    c2At c2e257.1.size theRedpart (theDruleFork c2e257.1.size).1
      (theDruleFork c2e257.1.size).2 c2e257 = true := by
  decide +kernel

/-- Cut subtree 258 of a hubcap search of the hub size 8 presentation. -/
def c2e258 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .left])

theorem c2e258_ok :
    c2At c2e258.1.size theRedpart (theDruleFork c2e258.1.size).1
      (theDruleFork c2e258.1.size).2 c2e258 = true := by
  decide +kernel

/-- Cut subtree 259 of a hubcap search of the hub size 8 presentation. -/
def c2e259 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e259_ok :
    c2At c2e259.1.size theRedpart (theDruleFork c2e259.1.size).1
      (theDruleFork c2e259.1.size).2 c2e259 = true := by
  decide +kernel

/-- Cut subtree 260 of a hubcap search of the hub size 8 presentation. -/
def c2e260 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e260_ok :
    c2At c2e260.1.size theRedpart (theDruleFork c2e260.1.size).1
      (theDruleFork c2e260.1.size).2 c2e260 = true := by
  decide +kernel

/-- Cut subtree 261 of a hubcap search of the hub size 8 presentation. -/
def c2e261 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e261_ok :
    c2At c2e261.1.size theRedpart (theDruleFork c2e261.1.size).1
      (theDruleFork c2e261.1.size).2 c2e261 = true := by
  decide +kernel

/-- Cut subtree 262 of a hubcap search of the hub size 8 presentation. -/
def c2e262 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e262_ok :
    c2At c2e262.1.size theRedpart (theDruleFork c2e262.1.size).1
      (theDruleFork c2e262.1.size).2 c2e262 = true := by
  decide +kernel

/-- Cut subtree 263 of a hubcap search of the hub size 8 presentation. -/
def c2e263 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e263_ok :
    c2At c2e263.1.size theRedpart (theDruleFork c2e263.1.size).1
      (theDruleFork c2e263.1.size).2 c2e263 = true := by
  decide +kernel

/-- Cut subtree 264 of a hubcap search of the hub size 8 presentation. -/
def c2e264 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e264_ok :
    c2At c2e264.1.size theRedpart (theDruleFork c2e264.1.size).1
      (theDruleFork c2e264.1.size).2 c2e264 = true := by
  decide +kernel

/-- Cut subtree 265 of a hubcap search of the hub size 8 presentation. -/
def c2e265 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e265_ok :
    c2At c2e265.1.size theRedpart (theDruleFork c2e265.1.size).1
      (theDruleFork c2e265.1.size).2 c2e265 = true := by
  decide +kernel

/-- Cut subtree 266 of a hubcap search of the hub size 8 presentation. -/
def c2e266 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e266_ok :
    c2At c2e266.1.size theRedpart (theDruleFork c2e266.1.size).1
      (theDruleFork c2e266.1.size).2 c2e266 = true := by
  decide +kernel

/-- Cut subtree 267 of a hubcap search of the hub size 8 presentation. -/
def c2e267 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e267_ok :
    c2At c2e267.1.size theRedpart (theDruleFork c2e267.1.size).1
      (theDruleFork c2e267.1.size).2 c2e267 = true := by
  decide +kernel

/-- Cut subtree 268 of a hubcap search of the hub size 8 presentation. -/
def c2e268 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e268_ok :
    c2At c2e268.1.size theRedpart (theDruleFork c2e268.1.size).1
      (theDruleFork c2e268.1.size).2 c2e268 = true := by
  decide +kernel

/-- Cut subtree 269 of a hubcap search of the hub size 8 presentation. -/
def c2e269 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e269_ok :
    c2At c2e269.1.size theRedpart (theDruleFork c2e269.1.size).1
      (theDruleFork c2e269.1.size).2 c2e269 = true := by
  decide +kernel

/-- Cut subtree 270 of a hubcap search of the hub size 8 presentation. -/
def c2e270 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr89 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e270_ok :
    c2At c2e270.1.size theRedpart (theDruleFork c2e270.1.size).1
      (theDruleFork c2e270.1.size).2 c2e270 = true := by
  decide +kernel

/-- Cut subtree 271 of a hubcap search of the hub size 8 presentation. -/
def c2e271 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.left])

theorem c2e271_ok :
    c2At c2e271.1.size theRedpart (theDruleFork c2e271.1.size).1
      (theDruleFork c2e271.1.size).2 c2e271 = true := by
  decide +kernel

/-- Cut subtree 272 of a hubcap search of the hub size 8 presentation. -/
def c2e272 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .left])

theorem c2e272_ok :
    c2At c2e272.1.size theRedpart (theDruleFork c2e272.1.size).1
      (theDruleFork c2e272.1.size).2 c2e272 = true := by
  decide +kernel

/-- Cut subtree 273 of a hubcap search of the hub size 8 presentation. -/
def c2e273 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e273_ok :
    c2At c2e273.1.size theRedpart (theDruleFork c2e273.1.size).1
      (theDruleFork c2e273.1.size).2 c2e273 = true := by
  decide +kernel

/-- Cut subtree 274 of a hubcap search of the hub size 8 presentation. -/
def c2e274 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e274_ok :
    c2At c2e274.1.size theRedpart (theDruleFork c2e274.1.size).1
      (theDruleFork c2e274.1.size).2 c2e274 = true := by
  decide +kernel

/-- Cut subtree 275 of a hubcap search of the hub size 8 presentation. -/
def c2e275 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e275_ok :
    c2At c2e275.1.size theRedpart (theDruleFork c2e275.1.size).1
      (theDruleFork c2e275.1.size).2 c2e275 = true := by
  decide +kernel

/-- Cut subtree 276 of a hubcap search of the hub size 8 presentation. -/
def c2e276 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e276_ok :
    c2At c2e276.1.size theRedpart (theDruleFork c2e276.1.size).1
      (theDruleFork c2e276.1.size).2 c2e276 = true := by
  decide +kernel

/-- Cut subtree 277 of a hubcap search of the hub size 8 presentation. -/
def c2e277 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e277_ok :
    c2At c2e277.1.size theRedpart (theDruleFork c2e277.1.size).1
      (theDruleFork c2e277.1.size).2 c2e277 = true := by
  decide +kernel

/-- Cut subtree 278 of a hubcap search of the hub size 8 presentation. -/
def c2e278 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e278_ok :
    c2At c2e278.1.size theRedpart (theDruleFork c2e278.1.size).1
      (theDruleFork c2e278.1.size).2 c2e278 = true := by
  decide +kernel

/-- Cut subtree 279 of a hubcap search of the hub size 8 presentation. -/
def c2e279 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e279_ok :
    c2At c2e279.1.size theRedpart (theDruleFork c2e279.1.size).1
      (theDruleFork c2e279.1.size).2 c2e279 = true := by
  decide +kernel

/-- Cut subtree 280 of a hubcap search of the hub size 8 presentation. -/
def c2e280 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e280_ok :
    c2At c2e280.1.size theRedpart (theDruleFork c2e280.1.size).1
      (theDruleFork c2e280.1.size).2 c2e280 = true := by
  decide +kernel

/-- Cut subtree 281 of a hubcap search of the hub size 8 presentation. -/
def c2e281 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e281_ok :
    c2At c2e281.1.size theRedpart (theDruleFork c2e281.1.size).1
      (theDruleFork c2e281.1.size).2 c2e281 = true := by
  decide +kernel

/-- Cut subtree 282 of a hubcap search of the hub size 8 presentation. -/
def c2e282 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e282_ok :
    c2At c2e282.1.size theRedpart (theDruleFork c2e282.1.size).1
      (theDruleFork c2e282.1.size).2 c2e282 = true := by
  decide +kernel

/-- Cut subtree 283 of a hubcap search of the hub size 8 presentation. -/
def c2e283 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e283_ok :
    c2At c2e283.1.size theRedpart (theDruleFork c2e283.1.size).1
      (theDruleFork c2e283.1.size).2 c2e283 = true := by
  decide +kernel

/-- Cut subtree 284 of a hubcap search of the hub size 8 presentation. -/
def c2e284 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr77 .pr59 (.cons .pr67 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e284_ok :
    c2At c2e284.1.size theRedpart (theDruleFork c2e284.1.size).1
      (theDruleFork c2e284.1.size).2 c2e284 = true := by
  decide +kernel

/-- Cut subtree 285 of a hubcap search of the hub size 8 presentation. -/
def c2e285 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.left])

theorem c2e285_ok :
    c2At c2e285.1.size theRedpart (theDruleFork c2e285.1.size).1
      (theDruleFork c2e285.1.size).2 c2e285 = true := by
  decide +kernel

/-- Cut subtree 286 of a hubcap search of the hub size 8 presentation. -/
def c2e286 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .left])

theorem c2e286_ok :
    c2At c2e286.1.size theRedpart (theDruleFork c2e286.1.size).1
      (theDruleFork c2e286.1.size).2 c2e286 = true := by
  decide +kernel

/-- Cut subtree 287 of a hubcap search of the hub size 8 presentation. -/
def c2e287 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e287_ok :
    c2At c2e287.1.size theRedpart (theDruleFork c2e287.1.size).1
      (theDruleFork c2e287.1.size).2 c2e287 = true := by
  decide +kernel

/-- Cut subtree 288 of a hubcap search of the hub size 8 presentation. -/
def c2e288 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e288_ok :
    c2At c2e288.1.size theRedpart (theDruleFork c2e288.1.size).1
      (theDruleFork c2e288.1.size).2 c2e288 = true := by
  decide +kernel

/-- Cut subtree 289 of a hubcap search of the hub size 8 presentation. -/
def c2e289 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e289_ok :
    c2At c2e289.1.size theRedpart (theDruleFork c2e289.1.size).1
      (theDruleFork c2e289.1.size).2 c2e289 = true := by
  decide +kernel

/-- Cut subtree 290 of a hubcap search of the hub size 8 presentation. -/
def c2e290 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e290_ok :
    c2At c2e290.1.size theRedpart (theDruleFork c2e290.1.size).1
      (theDruleFork c2e290.1.size).2 c2e290 = true := by
  decide +kernel

/-- Cut subtree 291 of a hubcap search of the hub size 8 presentation. -/
def c2e291 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e291_ok :
    c2At c2e291.1.size theRedpart (theDruleFork c2e291.1.size).1
      (theDruleFork c2e291.1.size).2 c2e291 = true := by
  decide +kernel

/-- Cut subtree 292 of a hubcap search of the hub size 8 presentation. -/
def c2e292 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e292_ok :
    c2At c2e292.1.size theRedpart (theDruleFork c2e292.1.size).1
      (theDruleFork c2e292.1.size).2 c2e292 = true := by
  decide +kernel

/-- Cut subtree 293 of a hubcap search of the hub size 8 presentation. -/
def c2e293 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e293_ok :
    c2At c2e293.1.size theRedpart (theDruleFork c2e293.1.size).1
      (theDruleFork c2e293.1.size).2 c2e293 = true := by
  decide +kernel

/-- Cut subtree 294 of a hubcap search of the hub size 8 presentation. -/
def c2e294 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e294_ok :
    c2At c2e294.1.size theRedpart (theDruleFork c2e294.1.size).1
      (theDruleFork c2e294.1.size).2 c2e294 = true := by
  decide +kernel

/-- Cut subtree 295 of a hubcap search of the hub size 8 presentation. -/
def c2e295 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e295_ok :
    c2At c2e295.1.size theRedpart (theDruleFork c2e295.1.size).1
      (theDruleFork c2e295.1.size).2 c2e295 = true := by
  decide +kernel

/-- Cut subtree 296 of a hubcap search of the hub size 8 presentation. -/
def c2e296 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e296_ok :
    c2At c2e296.1.size theRedpart (theDruleFork c2e296.1.size).1
      (theDruleFork c2e296.1.size).2 c2e296 = true := by
  decide +kernel

/-- Cut subtree 297 of a hubcap search of the hub size 8 presentation. -/
def c2e297 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e297_ok :
    c2At c2e297.1.size theRedpart (theDruleFork c2e297.1.size).1
      (theDruleFork c2e297.1.size).2 c2e297 = true := by
  decide +kernel

/-- Cut subtree 298 of a hubcap search of the hub size 8 presentation. -/
def c2e298 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr66 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e298_ok :
    c2At c2e298.1.size theRedpart (theDruleFork c2e298.1.size).1
      (theDruleFork c2e298.1.size).2 c2e298 = true := by
  decide +kernel

/-- Cut subtree 299 of a hubcap search of the hub size 8 presentation. -/
def c2e299 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.left])

theorem c2e299_ok :
    c2At c2e299.1.size theRedpart (theDruleFork c2e299.1.size).1
      (theDruleFork c2e299.1.size).2 c2e299 = true := by
  decide +kernel

/-- Cut subtree 300 of a hubcap search of the hub size 8 presentation. -/
def c2e300 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .left])

theorem c2e300_ok :
    c2At c2e300.1.size theRedpart (theDruleFork c2e300.1.size).1
      (theDruleFork c2e300.1.size).2 c2e300 = true := by
  decide +kernel

/-- Cut subtree 301 of a hubcap search of the hub size 8 presentation. -/
def c2e301 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e301_ok :
    c2At c2e301.1.size theRedpart (theDruleFork c2e301.1.size).1
      (theDruleFork c2e301.1.size).2 c2e301 = true := by
  decide +kernel

/-- Cut subtree 302 of a hubcap search of the hub size 8 presentation. -/
def c2e302 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e302_ok :
    c2At c2e302.1.size theRedpart (theDruleFork c2e302.1.size).1
      (theDruleFork c2e302.1.size).2 c2e302 = true := by
  decide +kernel

/-- Cut subtree 303 of a hubcap search of the hub size 8 presentation. -/
def c2e303 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e303_ok :
    c2At c2e303.1.size theRedpart (theDruleFork c2e303.1.size).1
      (theDruleFork c2e303.1.size).2 c2e303 = true := by
  decide +kernel

/-- Cut subtree 304 of a hubcap search of the hub size 8 presentation. -/
def c2e304 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e304_ok :
    c2At c2e304.1.size theRedpart (theDruleFork c2e304.1.size).1
      (theDruleFork c2e304.1.size).2 c2e304 = true := by
  decide +kernel

/-- Cut subtree 305 of a hubcap search of the hub size 8 presentation. -/
def c2e305 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e305_ok :
    c2At c2e305.1.size theRedpart (theDruleFork c2e305.1.size).1
      (theDruleFork c2e305.1.size).2 c2e305 = true := by
  decide +kernel

/-- Cut subtree 306 of a hubcap search of the hub size 8 presentation. -/
def c2e306 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e306_ok :
    c2At c2e306.1.size theRedpart (theDruleFork c2e306.1.size).1
      (theDruleFork c2e306.1.size).2 c2e306 = true := by
  decide +kernel

/-- Cut subtree 307 of a hubcap search of the hub size 8 presentation. -/
def c2e307 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e307_ok :
    c2At c2e307.1.size theRedpart (theDruleFork c2e307.1.size).1
      (theDruleFork c2e307.1.size).2 c2e307 = true := by
  decide +kernel

/-- Cut subtree 308 of a hubcap search of the hub size 8 presentation. -/
def c2e308 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e308_ok :
    c2At c2e308.1.size theRedpart (theDruleFork c2e308.1.size).1
      (theDruleFork c2e308.1.size).2 c2e308 = true := by
  decide +kernel

/-- Cut subtree 309 of a hubcap search of the hub size 8 presentation. -/
def c2e309 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e309_ok :
    c2At c2e309.1.size theRedpart (theDruleFork c2e309.1.size).1
      (theDruleFork c2e309.1.size).2 c2e309 = true := by
  decide +kernel

/-- Cut subtree 310 of a hubcap search of the hub size 8 presentation. -/
def c2e310 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e310_ok :
    c2At c2e310.1.size theRedpart (theDruleFork c2e310.1.size).1
      (theDruleFork c2e310.1.size).2 c2e310 = true := by
  decide +kernel

/-- Cut subtree 311 of a hubcap search of the hub size 8 presentation. -/
def c2e311 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e311_ok :
    c2At c2e311.1.size theRedpart (theDruleFork c2e311.1.size).1
      (theDruleFork c2e311.1.size).2 c2e311 = true := by
  decide +kernel

/-- Cut subtree 312 of a hubcap search of the hub size 8 presentation. -/
def c2e312 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr77 .pr69 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr77 .pr69 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e312_ok :
    c2At c2e312.1.size theRedpart (theDruleFork c2e312.1.size).1
      (theDruleFork c2e312.1.size).2 c2e312 = true := by
  decide +kernel

/-- Cut subtree 313 of a hubcap search of the hub size 8 presentation. -/
def c2e313 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.left])

theorem c2e313_ok :
    c2At c2e313.1.size theRedpart (theDruleFork c2e313.1.size).1
      (theDruleFork c2e313.1.size).2 c2e313 = true := by
  decide +kernel

/-- Cut subtree 314 of a hubcap search of the hub size 8 presentation. -/
def c2e314 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .left])

theorem c2e314_ok :
    c2At c2e314.1.size theRedpart (theDruleFork c2e314.1.size).1
      (theDruleFork c2e314.1.size).2 c2e314 = true := by
  decide +kernel

/-- Cut subtree 315 of a hubcap search of the hub size 8 presentation. -/
def c2e315 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e315_ok :
    c2At c2e315.1.size theRedpart (theDruleFork c2e315.1.size).1
      (theDruleFork c2e315.1.size).2 c2e315 = true := by
  decide +kernel

/-- Cut subtree 316 of a hubcap search of the hub size 8 presentation. -/
def c2e316 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e316_ok :
    c2At c2e316.1.size theRedpart (theDruleFork c2e316.1.size).1
      (theDruleFork c2e316.1.size).2 c2e316 = true := by
  decide +kernel

/-- Cut subtree 317 of a hubcap search of the hub size 8 presentation. -/
def c2e317 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e317_ok :
    c2At c2e317.1.size theRedpart (theDruleFork c2e317.1.size).1
      (theDruleFork c2e317.1.size).2 c2e317 = true := by
  decide +kernel

/-- Cut subtree 318 of a hubcap search of the hub size 8 presentation. -/
def c2e318 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e318_ok :
    c2At c2e318.1.size theRedpart (theDruleFork c2e318.1.size).1
      (theDruleFork c2e318.1.size).2 c2e318 = true := by
  decide +kernel

/-- Cut subtree 319 of a hubcap search of the hub size 8 presentation. -/
def c2e319 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e319_ok :
    c2At c2e319.1.size theRedpart (theDruleFork c2e319.1.size).1
      (theDruleFork c2e319.1.size).2 c2e319 = true := by
  decide +kernel

/-- Cut subtree 320 of a hubcap search of the hub size 8 presentation. -/
def c2e320 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e320_ok :
    c2At c2e320.1.size theRedpart (theDruleFork c2e320.1.size).1
      (theDruleFork c2e320.1.size).2 c2e320 = true := by
  decide +kernel

/-- Cut subtree 321 of a hubcap search of the hub size 8 presentation. -/
def c2e321 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e321_ok :
    c2At c2e321.1.size theRedpart (theDruleFork c2e321.1.size).1
      (theDruleFork c2e321.1.size).2 c2e321 = true := by
  decide +kernel

/-- Cut subtree 322 of a hubcap search of the hub size 8 presentation. -/
def c2e322 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e322_ok :
    c2At c2e322.1.size theRedpart (theDruleFork c2e322.1.size).1
      (theDruleFork c2e322.1.size).2 c2e322 = true := by
  decide +kernel

/-- Cut subtree 323 of a hubcap search of the hub size 8 presentation. -/
def c2e323 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e323_ok :
    c2At c2e323.1.size theRedpart (theDruleFork c2e323.1.size).1
      (theDruleFork c2e323.1.size).2 c2e323 = true := by
  decide +kernel

/-- Cut subtree 324 of a hubcap search of the hub size 8 presentation. -/
def c2e324 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e324_ok :
    c2At c2e324.1.size theRedpart (theDruleFork c2e324.1.size).1
      (theDruleFork c2e324.1.size).2 c2e324 = true := by
  decide +kernel

/-- Cut subtree 325 of a hubcap search of the hub size 8 presentation. -/
def c2e325 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e325_ok :
    c2At c2e325.1.size theRedpart (theDruleFork c2e325.1.size).1
      (theDruleFork c2e325.1.size).2 c2e325 = true := by
  decide +kernel

/-- Cut subtree 326 of a hubcap search of the hub size 8 presentation. -/
def c2e326 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr66 .pr59 (.cons .pr67 .pr79 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e326_ok :
    c2At c2e326.1.size theRedpart (theDruleFork c2e326.1.size).1
      (theDruleFork c2e326.1.size).2 c2e326 = true := by
  decide +kernel

/-- Cut subtree 327 of a hubcap search of the hub size 8 presentation. -/
def c2e327 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.left])

theorem c2e327_ok :
    c2At c2e327.1.size theRedpart (theDruleFork c2e327.1.size).1
      (theDruleFork c2e327.1.size).2 c2e327 = true := by
  decide +kernel

/-- Cut subtree 328 of a hubcap search of the hub size 8 presentation. -/
def c2e328 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .left])

theorem c2e328_ok :
    c2At c2e328.1.size theRedpart (theDruleFork c2e328.1.size).1
      (theDruleFork c2e328.1.size).2 c2e328 = true := by
  decide +kernel

/-- Cut subtree 329 of a hubcap search of the hub size 8 presentation. -/
def c2e329 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e329_ok :
    c2At c2e329.1.size theRedpart (theDruleFork c2e329.1.size).1
      (theDruleFork c2e329.1.size).2 c2e329 = true := by
  decide +kernel

/-- Cut subtree 330 of a hubcap search of the hub size 8 presentation. -/
def c2e330 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e330_ok :
    c2At c2e330.1.size theRedpart (theDruleFork c2e330.1.size).1
      (theDruleFork c2e330.1.size).2 c2e330 = true := by
  decide +kernel

/-- Cut subtree 331 of a hubcap search of the hub size 8 presentation. -/
def c2e331 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e331_ok :
    c2At c2e331.1.size theRedpart (theDruleFork c2e331.1.size).1
      (theDruleFork c2e331.1.size).2 c2e331 = true := by
  decide +kernel

/-- Cut subtree 332 of a hubcap search of the hub size 8 presentation. -/
def c2e332 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e332_ok :
    c2At c2e332.1.size theRedpart (theDruleFork c2e332.1.size).1
      (theDruleFork c2e332.1.size).2 c2e332 = true := by
  decide +kernel

/-- Cut subtree 333 of a hubcap search of the hub size 8 presentation. -/
def c2e333 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e333_ok :
    c2At c2e333.1.size theRedpart (theDruleFork c2e333.1.size).1
      (theDruleFork c2e333.1.size).2 c2e333 = true := by
  decide +kernel

/-- Cut subtree 334 of a hubcap search of the hub size 8 presentation. -/
def c2e334 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e334_ok :
    c2At c2e334.1.size theRedpart (theDruleFork c2e334.1.size).1
      (theDruleFork c2e334.1.size).2 c2e334 = true := by
  decide +kernel

/-- Cut subtree 335 of a hubcap search of the hub size 8 presentation. -/
def c2e335 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e335_ok :
    c2At c2e335.1.size theRedpart (theDruleFork c2e335.1.size).1
      (theDruleFork c2e335.1.size).2 c2e335 = true := by
  decide +kernel

/-- Cut subtree 336 of a hubcap search of the hub size 8 presentation. -/
def c2e336 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e336_ok :
    c2At c2e336.1.size theRedpart (theDruleFork c2e336.1.size).1
      (theDruleFork c2e336.1.size).2 c2e336 = true := by
  decide +kernel

/-- Cut subtree 337 of a hubcap search of the hub size 8 presentation. -/
def c2e337 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e337_ok :
    c2At c2e337.1.size theRedpart (theDruleFork c2e337.1.size).1
      (theDruleFork c2e337.1.size).2 c2e337 = true := by
  decide +kernel

/-- Cut subtree 338 of a hubcap search of the hub size 8 presentation. -/
def c2e338 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e338_ok :
    c2At c2e338.1.size theRedpart (theDruleFork c2e338.1.size).1
      (theDruleFork c2e338.1.size).2 c2e338 = true := by
  decide +kernel

/-- Cut subtree 339 of a hubcap search of the hub size 8 presentation. -/
def c2e339 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr67 .pr55 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons6 .pr59 .pr55 (.cons .pr67 .pr66 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e339_ok :
    c2At c2e339.1.size theRedpart (theDruleFork c2e339.1.size).1
      (theDruleFork c2e339.1.size).2 c2e339 = true := by
  decide +kernel

/-- The cut subtrees of part 4. -/
def cut4Entries : List (Part × ℕ × ℤ × List C2Dir) :=
  [c2e244, c2e245, c2e246, c2e247, c2e248, c2e249, c2e250, c2e251, c2e252, c2e253, c2e254, c2e255,
    c2e256, c2e257, c2e258, c2e259, c2e260, c2e261, c2e262, c2e263, c2e264, c2e265, c2e266, c2e267,
    c2e268, c2e269, c2e270, c2e271, c2e272, c2e273, c2e274, c2e275, c2e276, c2e277, c2e278, c2e279,
    c2e280, c2e281, c2e282, c2e283, c2e284, c2e285, c2e286, c2e287, c2e288, c2e289, c2e290, c2e291,
    c2e292, c2e293, c2e294, c2e295, c2e296, c2e297, c2e298, c2e299, c2e300, c2e301, c2e302, c2e303,
    c2e304, c2e305, c2e306, c2e307, c2e308, c2e309, c2e310, c2e311, c2e312, c2e313, c2e314, c2e315,
    c2e316, c2e317, c2e318, c2e319, c2e320, c2e321, c2e322, c2e323, c2e324, c2e325, c2e326, c2e327,
    c2e328, c2e329, c2e330, c2e331, c2e332, c2e333, c2e334, c2e335, c2e336, c2e337, c2e338, c2e339]

theorem cut4Entries_ok : ∀ e ∈ cut4Entries,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
  refine List.forall_mem_cons.2 ⟨c2e244_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e245_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e246_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e247_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e248_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e249_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e250_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e251_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e252_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e253_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e254_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e255_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e256_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e257_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e258_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e259_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e260_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e261_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e262_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e263_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e264_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e265_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e266_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e267_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e268_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e269_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e270_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e271_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e272_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e273_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e274_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e275_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e276_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e277_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e278_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e279_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e280_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e281_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e282_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e283_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e284_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e285_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e286_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e287_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e288_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e289_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e290_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e291_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e292_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e293_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e294_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e295_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e296_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e297_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e298_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e299_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e300_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e301_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e302_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e303_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e304_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e305_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e306_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e307_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e308_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e309_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e310_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e311_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e312_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e313_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e314_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e315_ok, ?_⟩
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
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
