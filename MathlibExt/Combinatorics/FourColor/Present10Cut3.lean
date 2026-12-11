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
# Presentation for hub size 10, hubcap search part 3

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present10.v`): subtrees of the discharging searches of heavy hubcaps of the presentation for
hub size 10, each checked by the kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present10

/-- Cut subtree 185 of a hubcap search of the hub size 10 presentation. -/
def c2e185 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e185_ok :
    c2At c2e185.1.size theRedpart (theDruleFork c2e185.1.size).1
      (theDruleFork c2e185.1.size).2 c2e185 = true := by
  decide +kernel

/-- Cut subtree 186 of a hubcap search of the hub size 10 presentation. -/
def c2e186 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e186_ok :
    c2At c2e186.1.size theRedpart (theDruleFork c2e186.1.size).1
      (theDruleFork c2e186.1.size).2 c2e186 = true := by
  decide +kernel

/-- Cut subtree 187 of a hubcap search of the hub size 10 presentation. -/
def c2e187 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e187_ok :
    c2At c2e187.1.size theRedpart (theDruleFork c2e187.1.size).1
      (theDruleFork c2e187.1.size).2 c2e187 = true := by
  decide +kernel

/-- Cut subtree 188 of a hubcap search of the hub size 10 presentation. -/
def c2e188 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e188_ok :
    c2At c2e188.1.size theRedpart (theDruleFork c2e188.1.size).1
      (theDruleFork c2e188.1.size).2 c2e188 = true := by
  decide +kernel

/-- Cut subtree 189 of a hubcap search of the hub size 10 presentation. -/
def c2e189 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 8, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right])

theorem c2e189_ok :
    c2At c2e189.1.size theRedpart (theDruleFork c2e189.1.size).1
      (theDruleFork c2e189.1.size).2 c2e189 = true := by
  decide +kernel

/-- Cut subtree 190 of a hubcap search of the hub size 10 presentation. -/
def c2e190 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.left])

theorem c2e190_ok :
    c2At c2e190.1.size theRedpart (theDruleFork c2e190.1.size).1
      (theDruleFork c2e190.1.size).2 c2e190 = true := by
  decide +kernel

/-- Cut subtree 191 of a hubcap search of the hub size 10 presentation. -/
def c2e191 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .left])

theorem c2e191_ok :
    c2At c2e191.1.size theRedpart (theDruleFork c2e191.1.size).1
      (theDruleFork c2e191.1.size).2 c2e191 = true := by
  decide +kernel

/-- Cut subtree 192 of a hubcap search of the hub size 10 presentation. -/
def c2e192 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .left])

theorem c2e192_ok :
    c2At c2e192.1.size theRedpart (theDruleFork c2e192.1.size).1
      (theDruleFork c2e192.1.size).2 c2e192 = true := by
  decide +kernel

/-- Cut subtree 193 of a hubcap search of the hub size 10 presentation. -/
def c2e193 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .left])

theorem c2e193_ok :
    c2At c2e193.1.size theRedpart (theDruleFork c2e193.1.size).1
      (theDruleFork c2e193.1.size).2 c2e193 = true := by
  decide +kernel

/-- Cut subtree 194 of a hubcap search of the hub size 10 presentation. -/
def c2e194 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .left])

theorem c2e194_ok :
    c2At c2e194.1.size theRedpart (theDruleFork c2e194.1.size).1
      (theDruleFork c2e194.1.size).2 c2e194 = true := by
  decide +kernel

/-- Cut subtree 195 of a hubcap search of the hub size 10 presentation. -/
def c2e195 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .left])

theorem c2e195_ok :
    c2At c2e195.1.size theRedpart (theDruleFork c2e195.1.size).1
      (theDruleFork c2e195.1.size).2 c2e195 = true := by
  decide +kernel

/-- Cut subtree 196 of a hubcap search of the hub size 10 presentation. -/
def c2e196 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e196_ok :
    c2At c2e196.1.size theRedpart (theDruleFork c2e196.1.size).1
      (theDruleFork c2e196.1.size).2 c2e196 = true := by
  decide +kernel

/-- Cut subtree 197 of a hubcap search of the hub size 10 presentation. -/
def c2e197 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e197_ok :
    c2At c2e197.1.size theRedpart (theDruleFork c2e197.1.size).1
      (theDruleFork c2e197.1.size).2 c2e197 = true := by
  decide +kernel

/-- Cut subtree 198 of a hubcap search of the hub size 10 presentation. -/
def c2e198 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e198_ok :
    c2At c2e198.1.size theRedpart (theDruleFork c2e198.1.size).1
      (theDruleFork c2e198.1.size).2 c2e198 = true := by
  decide +kernel

/-- Cut subtree 199 of a hubcap search of the hub size 10 presentation. -/
def c2e199 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e199_ok :
    c2At c2e199.1.size theRedpart (theDruleFork c2e199.1.size).1
      (theDruleFork c2e199.1.size).2 c2e199 = true := by
  decide +kernel

/-- Cut subtree 200 of a hubcap search of the hub size 10 presentation. -/
def c2e200 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e200_ok :
    c2At c2e200.1.size theRedpart (theDruleFork c2e200.1.size).1
      (theDruleFork c2e200.1.size).2 c2e200 = true := by
  decide +kernel

/-- Cut subtree 201 of a hubcap search of the hub size 10 presentation. -/
def c2e201 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e201_ok :
    c2At c2e201.1.size theRedpart (theDruleFork c2e201.1.size).1
      (theDruleFork c2e201.1.size).2 c2e201 = true := by
  decide +kernel

/-- Cut subtree 202 of a hubcap search of the hub size 10 presentation. -/
def c2e202 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .left])

theorem c2e202_ok :
    c2At c2e202.1.size theRedpart (theDruleFork c2e202.1.size).1
      (theDruleFork c2e202.1.size).2 c2e202 = true := by
  decide +kernel

/-- Cut subtree 203 of a hubcap search of the hub size 10 presentation. -/
def c2e203 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .left])

theorem c2e203_ok :
    c2At c2e203.1.size theRedpart (theDruleFork c2e203.1.size).1
      (theDruleFork c2e203.1.size).2 c2e203 = true := by
  decide +kernel

/-- Cut subtree 204 of a hubcap search of the hub size 10 presentation. -/
def c2e204 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e204_ok :
    c2At c2e204.1.size theRedpart (theDruleFork c2e204.1.size).1
      (theDruleFork c2e204.1.size).2 c2e204 = true := by
  decide +kernel

/-- Cut subtree 205 of a hubcap search of the hub size 10 presentation. -/
def c2e205 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e205_ok :
    c2At c2e205.1.size theRedpart (theDruleFork c2e205.1.size).1
      (theDruleFork c2e205.1.size).2 c2e205 = true := by
  decide +kernel

/-- Cut subtree 206 of a hubcap search of the hub size 10 presentation. -/
def c2e206 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e206_ok :
    c2At c2e206.1.size theRedpart (theDruleFork c2e206.1.size).1
      (theDruleFork c2e206.1.size).2 c2e206 = true := by
  decide +kernel

/-- Cut subtree 207 of a hubcap search of the hub size 10 presentation. -/
def c2e207 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e207_ok :
    c2At c2e207.1.size theRedpart (theDruleFork c2e207.1.size).1
      (theDruleFork c2e207.1.size).2 c2e207 = true := by
  decide +kernel

/-- Cut subtree 208 of a hubcap search of the hub size 10 presentation. -/
def c2e208 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e208_ok :
    c2At c2e208.1.size theRedpart (theDruleFork c2e208.1.size).1
      (theDruleFork c2e208.1.size).2 c2e208 = true := by
  decide +kernel

/-- Cut subtree 209 of a hubcap search of the hub size 10 presentation. -/
def c2e209 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e209_ok :
    c2At c2e209.1.size theRedpart (theDruleFork c2e209.1.size).1
      (theDruleFork c2e209.1.size).2 c2e209 = true := by
  decide +kernel

/-- Cut subtree 210 of a hubcap search of the hub size 10 presentation. -/
def c2e210 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e210_ok :
    c2At c2e210.1.size theRedpart (theDruleFork c2e210.1.size).1
      (theDruleFork c2e210.1.size).2 c2e210 = true := by
  decide +kernel

/-- Cut subtree 211 of a hubcap search of the hub size 10 presentation. -/
def c2e211 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e211_ok :
    c2At c2e211.1.size theRedpart (theDruleFork c2e211.1.size).1
      (theDruleFork c2e211.1.size).2 c2e211 = true := by
  decide +kernel

/-- Cut subtree 212 of a hubcap search of the hub size 10 presentation. -/
def c2e212 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 4, 9, [.right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right])

theorem c2e212_ok :
    c2At c2e212.1.size theRedpart (theDruleFork c2e212.1.size).1
      (theDruleFork c2e212.1.size).2 c2e212 = true := by
  decide +kernel

/-- Cut subtree 213 of a hubcap search of the hub size 10 presentation. -/
def c2e213 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 8, [.left])

theorem c2e213_ok :
    c2At c2e213.1.size theRedpart (theDruleFork c2e213.1.size).1
      (theDruleFork c2e213.1.size).2 c2e213 = true := by
  decide +kernel

/-- Cut subtree 214 of a hubcap search of the hub size 10 presentation. -/
def c2e214 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 8, [.right, .left])

theorem c2e214_ok :
    c2At c2e214.1.size theRedpart (theDruleFork c2e214.1.size).1
      (theDruleFork c2e214.1.size).2 c2e214 = true := by
  decide +kernel

/-- Cut subtree 215 of a hubcap search of the hub size 10 presentation. -/
def c2e215 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 8, [.right, .right, .left])

theorem c2e215_ok :
    c2At c2e215.1.size theRedpart (theDruleFork c2e215.1.size).1
      (theDruleFork c2e215.1.size).2 c2e215 = true := by
  decide +kernel

/-- Cut subtree 216 of a hubcap search of the hub size 10 presentation. -/
def c2e216 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 8, [.right, .right, .right, .left])

theorem c2e216_ok :
    c2At c2e216.1.size theRedpart (theDruleFork c2e216.1.size).1
      (theDruleFork c2e216.1.size).2 c2e216 = true := by
  decide +kernel

/-- Cut subtree 217 of a hubcap search of the hub size 10 presentation. -/
def c2e217 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 8, [.right, .right, .right, .right, .left])

theorem c2e217_ok :
    c2At c2e217.1.size theRedpart (theDruleFork c2e217.1.size).1
      (theDruleFork c2e217.1.size).2 c2e217 = true := by
  decide +kernel

/-- Cut subtree 218 of a hubcap search of the hub size 10 presentation. -/
def c2e218 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 8, [.right, .right, .right, .right, .right, .left])

theorem c2e218_ok :
    c2At c2e218.1.size theRedpart (theDruleFork c2e218.1.size).1
      (theDruleFork c2e218.1.size).2 c2e218 = true := by
  decide +kernel

/-- Cut subtree 219 of a hubcap search of the hub size 10 presentation. -/
def c2e219 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 8, [.right, .right, .right, .right, .right, .right, .left])

theorem c2e219_ok :
    c2At c2e219.1.size theRedpart (theDruleFork c2e219.1.size).1
      (theDruleFork c2e219.1.size).2 c2e219 = true := by
  decide +kernel

/-- Cut subtree 220 of a hubcap search of the hub size 10 presentation. -/
def c2e220 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr55 .pr59 (.cons .pr55 .pr55 (.cons .pr67 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59
    (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr55 .pr59
    .nil)))))))))), 2, 8, [.right, .right, .right, .right, .right, .right, .right])

theorem c2e220_ok :
    c2At c2e220.1.size theRedpart (theDruleFork c2e220.1.size).1
      (theDruleFork c2e220.1.size).2 c2e220 = true := by
  decide +kernel

/-- The cut subtrees of part 3. -/
def cut3Entries : List (Part × ℕ × ℤ × List C2Dir) :=
  [c2e185, c2e186, c2e187, c2e188, c2e189, c2e190, c2e191, c2e192, c2e193, c2e194, c2e195, c2e196,
    c2e197, c2e198, c2e199, c2e200, c2e201, c2e202, c2e203, c2e204, c2e205, c2e206, c2e207, c2e208,
    c2e209, c2e210, c2e211, c2e212, c2e213, c2e214, c2e215, c2e216, c2e217, c2e218, c2e219, c2e220]

theorem cut3Entries_ok : ∀ e ∈ cut3Entries,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
  refine List.forall_mem_cons.2 ⟨c2e185_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e186_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e187_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e188_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e189_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e190_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e191_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e192_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e193_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e194_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e195_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e196_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e197_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e198_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e199_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e200_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e201_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e202_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e203_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e204_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e205_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e206_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e207_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e208_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e209_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e210_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e211_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e212_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e213_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e214_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e215_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e216_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e217_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e218_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e219_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e220_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present10
