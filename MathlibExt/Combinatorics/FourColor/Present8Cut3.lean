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
# Presentation for hub size 8, hubcap search part 3

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): subtrees of the discharging searches of heavy hubcaps of the presentation for
hub size 8, each checked by the kernel.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Cut subtree 158 of a hubcap search of the hub size 8 presentation. -/
def c2e158 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e158_ok :
    c2At c2e158.1.size theRedpart (theDruleFork c2e158.1.size).1
      (theDruleFork c2e158.1.size).2 c2e158 = true := by
  decide +kernel

/-- Cut subtree 159 of a hubcap search of the hub size 8 presentation. -/
def c2e159 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e159_ok :
    c2At c2e159.1.size theRedpart (theDruleFork c2e159.1.size).1
      (theDruleFork c2e159.1.size).2 c2e159 = true := by
  decide +kernel

/-- Cut subtree 160 of a hubcap search of the hub size 8 presentation. -/
def c2e160 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e160_ok :
    c2At c2e160.1.size theRedpart (theDruleFork c2e160.1.size).1
      (theDruleFork c2e160.1.size).2 c2e160 = true := by
  decide +kernel

/-- Cut subtree 161 of a hubcap search of the hub size 8 presentation. -/
def c2e161 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e161_ok :
    c2At c2e161.1.size theRedpart (theDruleFork c2e161.1.size).1
      (theDruleFork c2e161.1.size).2 c2e161 = true := by
  decide +kernel

/-- Cut subtree 162 of a hubcap search of the hub size 8 presentation. -/
def c2e162 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e162_ok :
    c2At c2e162.1.size theRedpart (theDruleFork c2e162.1.size).1
      (theDruleFork c2e162.1.size).2 c2e162 = true := by
  decide +kernel

/-- Cut subtree 163 of a hubcap search of the hub size 8 presentation. -/
def c2e163 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e163_ok :
    c2At c2e163.1.size theRedpart (theDruleFork c2e163.1.size).1
      (theDruleFork c2e163.1.size).2 c2e163 = true := by
  decide +kernel

/-- Cut subtree 164 of a hubcap search of the hub size 8 presentation. -/
def c2e164 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e164_ok :
    c2At c2e164.1.size theRedpart (theDruleFork c2e164.1.size).1
      (theDruleFork c2e164.1.size).2 c2e164 = true := by
  decide +kernel

/-- Cut subtree 165 of a hubcap search of the hub size 8 presentation. -/
def c2e165 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e165_ok :
    c2At c2e165.1.size theRedpart (theDruleFork c2e165.1.size).1
      (theDruleFork c2e165.1.size).2 c2e165 = true := by
  decide +kernel

/-- Cut subtree 166 of a hubcap search of the hub size 8 presentation. -/
def c2e166 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e166_ok :
    c2At c2e166.1.size theRedpart (theDruleFork c2e166.1.size).1
      (theDruleFork c2e166.1.size).2 c2e166 = true := by
  decide +kernel

/-- Cut subtree 167 of a hubcap search of the hub size 8 presentation. -/
def c2e167 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e167_ok :
    c2At c2e167.1.size theRedpart (theDruleFork c2e167.1.size).1
      (theDruleFork c2e167.1.size).2 c2e167 = true := by
  decide +kernel

/-- Cut subtree 168 of a hubcap search of the hub size 8 presentation. -/
def c2e168 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e168_ok :
    c2At c2e168.1.size theRedpart (theDruleFork c2e168.1.size).1
      (theDruleFork c2e168.1.size).2 c2e168 = true := by
  decide +kernel

/-- Cut subtree 169 of a hubcap search of the hub size 8 presentation. -/
def c2e169 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr99 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right])

theorem c2e169_ok :
    c2At c2e169.1.size theRedpart (theDruleFork c2e169.1.size).1
      (theDruleFork c2e169.1.size).2 c2e169 = true := by
  decide +kernel

/-- Cut subtree 170 of a hubcap search of the hub size 8 presentation. -/
def c2e170 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.left])

theorem c2e170_ok :
    c2At c2e170.1.size theRedpart (theDruleFork c2e170.1.size).1
      (theDruleFork c2e170.1.size).2 c2e170 = true := by
  decide +kernel

/-- Cut subtree 171 of a hubcap search of the hub size 8 presentation. -/
def c2e171 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .left])

theorem c2e171_ok :
    c2At c2e171.1.size theRedpart (theDruleFork c2e171.1.size).1
      (theDruleFork c2e171.1.size).2 c2e171 = true := by
  decide +kernel

/-- Cut subtree 172 of a hubcap search of the hub size 8 presentation. -/
def c2e172 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .left])

theorem c2e172_ok :
    c2At c2e172.1.size theRedpart (theDruleFork c2e172.1.size).1
      (theDruleFork c2e172.1.size).2 c2e172 = true := by
  decide +kernel

/-- Cut subtree 173 of a hubcap search of the hub size 8 presentation. -/
def c2e173 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .right, .left])

theorem c2e173_ok :
    c2At c2e173.1.size theRedpart (theDruleFork c2e173.1.size).1
      (theDruleFork c2e173.1.size).2 c2e173 = true := by
  decide +kernel

/-- Cut subtree 174 of a hubcap search of the hub size 8 presentation. -/
def c2e174 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .right, .right, .left])

theorem c2e174_ok :
    c2At c2e174.1.size theRedpart (theDruleFork c2e174.1.size).1
      (theDruleFork c2e174.1.size).2 c2e174 = true := by
  decide +kernel

/-- Cut subtree 175 of a hubcap search of the hub size 8 presentation. -/
def c2e175 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e175_ok :
    c2At c2e175.1.size theRedpart (theDruleFork c2e175.1.size).1
      (theDruleFork c2e175.1.size).2 c2e175 = true := by
  decide +kernel

/-- Cut subtree 176 of a hubcap search of the hub size 8 presentation. -/
def c2e176 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e176_ok :
    c2At c2e176.1.size theRedpart (theDruleFork c2e176.1.size).1
      (theDruleFork c2e176.1.size).2 c2e176 = true := by
  decide +kernel

/-- Cut subtree 177 of a hubcap search of the hub size 8 presentation. -/
def c2e177 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e177_ok :
    c2At c2e177.1.size theRedpart (theDruleFork c2e177.1.size).1
      (theDruleFork c2e177.1.size).2 c2e177 = true := by
  decide +kernel

/-- Cut subtree 178 of a hubcap search of the hub size 8 presentation. -/
def c2e178 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e178_ok :
    c2At c2e178.1.size theRedpart (theDruleFork c2e178.1.size).1
      (theDruleFork c2e178.1.size).2 c2e178 = true := by
  decide +kernel

/-- Cut subtree 179 of a hubcap search of the hub size 8 presentation. -/
def c2e179 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e179_ok :
    c2At c2e179.1.size theRedpart (theDruleFork c2e179.1.size).1
      (theDruleFork c2e179.1.size).2 c2e179 = true := by
  decide +kernel

/-- Cut subtree 180 of a hubcap search of the hub size 8 presentation. -/
def c2e180 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e180_ok :
    c2At c2e180.1.size theRedpart (theDruleFork c2e180.1.size).1
      (theDruleFork c2e180.1.size).2 c2e180 = true := by
  decide +kernel

/-- Cut subtree 181 of a hubcap search of the hub size 8 presentation. -/
def c2e181 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e181_ok :
    c2At c2e181.1.size theRedpart (theDruleFork c2e181.1.size).1
      (theDruleFork c2e181.1.size).2 c2e181 = true := by
  decide +kernel

/-- Cut subtree 182 of a hubcap search of the hub size 8 presentation. -/
def c2e182 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e182_ok :
    c2At c2e182.1.size theRedpart (theDruleFork c2e182.1.size).1
      (theDruleFork c2e182.1.size).2 c2e182 = true := by
  decide +kernel

/-- Cut subtree 183 of a hubcap search of the hub size 8 presentation. -/
def c2e183 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e183_ok :
    c2At c2e183.1.size theRedpart (theDruleFork c2e183.1.size).1
      (theDruleFork c2e183.1.size).2 c2e183 = true := by
  decide +kernel

/-- Cut subtree 184 of a hubcap search of the hub size 8 presentation. -/
def c2e184 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr99 .pr59 (.cons .pr55 .pr59 .nil)))))))), 6, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right])

theorem c2e184_ok :
    c2At c2e184.1.size theRedpart (theDruleFork c2e184.1.size).1
      (theDruleFork c2e184.1.size).2 c2e184 = true := by
  decide +kernel

/-- Cut subtree 185 of a hubcap search of the hub size 8 presentation. -/
def c2e185 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.left])

theorem c2e185_ok :
    c2At c2e185.1.size theRedpart (theDruleFork c2e185.1.size).1
      (theDruleFork c2e185.1.size).2 c2e185 = true := by
  decide +kernel

/-- Cut subtree 186 of a hubcap search of the hub size 8 presentation. -/
def c2e186 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .left])

theorem c2e186_ok :
    c2At c2e186.1.size theRedpart (theDruleFork c2e186.1.size).1
      (theDruleFork c2e186.1.size).2 c2e186 = true := by
  decide +kernel

/-- Cut subtree 187 of a hubcap search of the hub size 8 presentation. -/
def c2e187 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e187_ok :
    c2At c2e187.1.size theRedpart (theDruleFork c2e187.1.size).1
      (theDruleFork c2e187.1.size).2 c2e187 = true := by
  decide +kernel

/-- Cut subtree 188 of a hubcap search of the hub size 8 presentation. -/
def c2e188 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e188_ok :
    c2At c2e188.1.size theRedpart (theDruleFork c2e188.1.size).1
      (theDruleFork c2e188.1.size).2 c2e188 = true := by
  decide +kernel

/-- Cut subtree 189 of a hubcap search of the hub size 8 presentation. -/
def c2e189 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e189_ok :
    c2At c2e189.1.size theRedpart (theDruleFork c2e189.1.size).1
      (theDruleFork c2e189.1.size).2 c2e189 = true := by
  decide +kernel

/-- Cut subtree 190 of a hubcap search of the hub size 8 presentation. -/
def c2e190 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e190_ok :
    c2At c2e190.1.size theRedpart (theDruleFork c2e190.1.size).1
      (theDruleFork c2e190.1.size).2 c2e190 = true := by
  decide +kernel

/-- Cut subtree 191 of a hubcap search of the hub size 8 presentation. -/
def c2e191 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e191_ok :
    c2At c2e191.1.size theRedpart (theDruleFork c2e191.1.size).1
      (theDruleFork c2e191.1.size).2 c2e191 = true := by
  decide +kernel

/-- Cut subtree 192 of a hubcap search of the hub size 8 presentation. -/
def c2e192 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e192_ok :
    c2At c2e192.1.size theRedpart (theDruleFork c2e192.1.size).1
      (theDruleFork c2e192.1.size).2 c2e192 = true := by
  decide +kernel

/-- Cut subtree 193 of a hubcap search of the hub size 8 presentation. -/
def c2e193 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e193_ok :
    c2At c2e193.1.size theRedpart (theDruleFork c2e193.1.size).1
      (theDruleFork c2e193.1.size).2 c2e193 = true := by
  decide +kernel

/-- Cut subtree 194 of a hubcap search of the hub size 8 presentation. -/
def c2e194 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e194_ok :
    c2At c2e194.1.size theRedpart (theDruleFork c2e194.1.size).1
      (theDruleFork c2e194.1.size).2 c2e194 = true := by
  decide +kernel

/-- Cut subtree 195 of a hubcap search of the hub size 8 presentation. -/
def c2e195 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e195_ok :
    c2At c2e195.1.size theRedpart (theDruleFork c2e195.1.size).1
      (theDruleFork c2e195.1.size).2 c2e195 = true := by
  decide +kernel

/-- Cut subtree 196 of a hubcap search of the hub size 8 presentation. -/
def c2e196 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e196_ok :
    c2At c2e196.1.size theRedpart (theDruleFork c2e196.1.size).1
      (theDruleFork c2e196.1.size).2 c2e196 = true := by
  decide +kernel

/-- Cut subtree 197 of a hubcap search of the hub size 8 presentation. -/
def c2e197 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e197_ok :
    c2At c2e197.1.size theRedpart (theDruleFork c2e197.1.size).1
      (theDruleFork c2e197.1.size).2 c2e197 = true := by
  decide +kernel

/-- Cut subtree 198 of a hubcap search of the hub size 8 presentation. -/
def c2e198 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr79 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e198_ok :
    c2At c2e198.1.size theRedpart (theDruleFork c2e198.1.size).1
      (theDruleFork c2e198.1.size).2 c2e198 = true := by
  decide +kernel

/-- Cut subtree 199 of a hubcap search of the hub size 8 presentation. -/
def c2e199 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.left])

theorem c2e199_ok :
    c2At c2e199.1.size theRedpart (theDruleFork c2e199.1.size).1
      (theDruleFork c2e199.1.size).2 c2e199 = true := by
  decide +kernel

/-- Cut subtree 200 of a hubcap search of the hub size 8 presentation. -/
def c2e200 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .left])

theorem c2e200_ok :
    c2At c2e200.1.size theRedpart (theDruleFork c2e200.1.size).1
      (theDruleFork c2e200.1.size).2 c2e200 = true := by
  decide +kernel

/-- Cut subtree 201 of a hubcap search of the hub size 8 presentation. -/
def c2e201 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e201_ok :
    c2At c2e201.1.size theRedpart (theDruleFork c2e201.1.size).1
      (theDruleFork c2e201.1.size).2 c2e201 = true := by
  decide +kernel

/-- Cut subtree 202 of a hubcap search of the hub size 8 presentation. -/
def c2e202 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e202_ok :
    c2At c2e202.1.size theRedpart (theDruleFork c2e202.1.size).1
      (theDruleFork c2e202.1.size).2 c2e202 = true := by
  decide +kernel

/-- Cut subtree 203 of a hubcap search of the hub size 8 presentation. -/
def c2e203 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e203_ok :
    c2At c2e203.1.size theRedpart (theDruleFork c2e203.1.size).1
      (theDruleFork c2e203.1.size).2 c2e203 = true := by
  decide +kernel

/-- Cut subtree 204 of a hubcap search of the hub size 8 presentation. -/
def c2e204 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e204_ok :
    c2At c2e204.1.size theRedpart (theDruleFork c2e204.1.size).1
      (theDruleFork c2e204.1.size).2 c2e204 = true := by
  decide +kernel

/-- Cut subtree 205 of a hubcap search of the hub size 8 presentation. -/
def c2e205 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e205_ok :
    c2At c2e205.1.size theRedpart (theDruleFork c2e205.1.size).1
      (theDruleFork c2e205.1.size).2 c2e205 = true := by
  decide +kernel

/-- Cut subtree 206 of a hubcap search of the hub size 8 presentation. -/
def c2e206 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e206_ok :
    c2At c2e206.1.size theRedpart (theDruleFork c2e206.1.size).1
      (theDruleFork c2e206.1.size).2 c2e206 = true := by
  decide +kernel

/-- Cut subtree 207 of a hubcap search of the hub size 8 presentation. -/
def c2e207 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e207_ok :
    c2At c2e207.1.size theRedpart (theDruleFork c2e207.1.size).1
      (theDruleFork c2e207.1.size).2 c2e207 = true := by
  decide +kernel

/-- Cut subtree 208 of a hubcap search of the hub size 8 presentation. -/
def c2e208 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e208_ok :
    c2At c2e208.1.size theRedpart (theDruleFork c2e208.1.size).1
      (theDruleFork c2e208.1.size).2 c2e208 = true := by
  decide +kernel

/-- Cut subtree 209 of a hubcap search of the hub size 8 presentation. -/
def c2e209 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e209_ok :
    c2At c2e209.1.size theRedpart (theDruleFork c2e209.1.size).1
      (theDruleFork c2e209.1.size).2 c2e209 = true := by
  decide +kernel

/-- Cut subtree 210 of a hubcap search of the hub size 8 presentation. -/
def c2e210 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e210_ok :
    c2At c2e210.1.size theRedpart (theDruleFork c2e210.1.size).1
      (theDruleFork c2e210.1.size).2 c2e210 = true := by
  decide +kernel

/-- Cut subtree 211 of a hubcap search of the hub size 8 presentation. -/
def c2e211 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e211_ok :
    c2At c2e211.1.size theRedpart (theDruleFork c2e211.1.size).1
      (theDruleFork c2e211.1.size).2 c2e211 = true := by
  decide +kernel

/-- Cut subtree 212 of a hubcap search of the hub size 8 presentation. -/
def c2e212 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 (.cons .pr79 .pr59
    (.cons .pr55 .pr59 (.cons .pr78 .pr59 (.cons .pr55 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right])

theorem c2e212_ok :
    c2At c2e212.1.size theRedpart (theDruleFork c2e212.1.size).1
      (theDruleFork c2e212.1.size).2 c2e212 = true := by
  decide +kernel

/-- Cut subtree 213 of a hubcap search of the hub size 8 presentation. -/
def c2e213 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.left])

theorem c2e213_ok :
    c2At c2e213.1.size theRedpart (theDruleFork c2e213.1.size).1
      (theDruleFork c2e213.1.size).2 c2e213 = true := by
  decide +kernel

/-- Cut subtree 214 of a hubcap search of the hub size 8 presentation. -/
def c2e214 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .left])

theorem c2e214_ok :
    c2At c2e214.1.size theRedpart (theDruleFork c2e214.1.size).1
      (theDruleFork c2e214.1.size).2 c2e214 = true := by
  decide +kernel

/-- Cut subtree 215 of a hubcap search of the hub size 8 presentation. -/
def c2e215 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e215_ok :
    c2At c2e215.1.size theRedpart (theDruleFork c2e215.1.size).1
      (theDruleFork c2e215.1.size).2 c2e215 = true := by
  decide +kernel

/-- Cut subtree 216 of a hubcap search of the hub size 8 presentation. -/
def c2e216 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e216_ok :
    c2At c2e216.1.size theRedpart (theDruleFork c2e216.1.size).1
      (theDruleFork c2e216.1.size).2 c2e216 = true := by
  decide +kernel

/-- Cut subtree 217 of a hubcap search of the hub size 8 presentation. -/
def c2e217 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e217_ok :
    c2At c2e217.1.size theRedpart (theDruleFork c2e217.1.size).1
      (theDruleFork c2e217.1.size).2 c2e217 = true := by
  decide +kernel

/-- Cut subtree 218 of a hubcap search of the hub size 8 presentation. -/
def c2e218 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e218_ok :
    c2At c2e218.1.size theRedpart (theDruleFork c2e218.1.size).1
      (theDruleFork c2e218.1.size).2 c2e218 = true := by
  decide +kernel

/-- Cut subtree 219 of a hubcap search of the hub size 8 presentation. -/
def c2e219 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e219_ok :
    c2At c2e219.1.size theRedpart (theDruleFork c2e219.1.size).1
      (theDruleFork c2e219.1.size).2 c2e219 = true := by
  decide +kernel

/-- Cut subtree 220 of a hubcap search of the hub size 8 presentation. -/
def c2e220 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e220_ok :
    c2At c2e220.1.size theRedpart (theDruleFork c2e220.1.size).1
      (theDruleFork c2e220.1.size).2 c2e220 = true := by
  decide +kernel

/-- Cut subtree 221 of a hubcap search of the hub size 8 presentation. -/
def c2e221 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e221_ok :
    c2At c2e221.1.size theRedpart (theDruleFork c2e221.1.size).1
      (theDruleFork c2e221.1.size).2 c2e221 = true := by
  decide +kernel

/-- Cut subtree 222 of a hubcap search of the hub size 8 presentation. -/
def c2e222 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e222_ok :
    c2At c2e222.1.size theRedpart (theDruleFork c2e222.1.size).1
      (theDruleFork c2e222.1.size).2 c2e222 = true := by
  decide +kernel

/-- Cut subtree 223 of a hubcap search of the hub size 8 presentation. -/
def c2e223 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e223_ok :
    c2At c2e223.1.size theRedpart (theDruleFork c2e223.1.size).1
      (theDruleFork c2e223.1.size).2 c2e223 = true := by
  decide +kernel

/-- Cut subtree 224 of a hubcap search of the hub size 8 presentation. -/
def c2e224 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e224_ok :
    c2At c2e224.1.size theRedpart (theDruleFork c2e224.1.size).1
      (theDruleFork c2e224.1.size).2 c2e224 = true := by
  decide +kernel

/-- Cut subtree 225 of a hubcap search of the hub size 8 presentation. -/
def c2e225 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e225_ok :
    c2At c2e225.1.size theRedpart (theDruleFork c2e225.1.size).1
      (theDruleFork c2e225.1.size).2 c2e225 = true := by
  decide +kernel

/-- Cut subtree 226 of a hubcap search of the hub size 8 presentation. -/
def c2e226 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e226_ok :
    c2At c2e226.1.size theRedpart (theDruleFork c2e226.1.size).1
      (theDruleFork c2e226.1.size).2 c2e226 = true := by
  decide +kernel

/-- Cut subtree 227 of a hubcap search of the hub size 8 presentation. -/
def c2e227 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .left])

theorem c2e227_ok :
    c2At c2e227.1.size theRedpart (theDruleFork c2e227.1.size).1
      (theDruleFork c2e227.1.size).2 c2e227 = true := by
  decide +kernel

/-- Cut subtree 228 of a hubcap search of the hub size 8 presentation. -/
def c2e228 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .left])

theorem c2e228_ok :
    c2At c2e228.1.size theRedpart (theDruleFork c2e228.1.size).1
      (theDruleFork c2e228.1.size).2 c2e228 = true := by
  decide +kernel

/-- Cut subtree 229 of a hubcap search of the hub size 8 presentation. -/
def c2e229 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .left])

theorem c2e229_ok :
    c2At c2e229.1.size theRedpart (theDruleFork c2e229.1.size).1
      (theDruleFork c2e229.1.size).2 c2e229 = true := by
  decide +kernel

/-- Cut subtree 230 of a hubcap search of the hub size 8 presentation. -/
def c2e230 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr89 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right,
    .right, .right, .right])

theorem c2e230_ok :
    c2At c2e230.1.size theRedpart (theDruleFork c2e230.1.size).1
      (theDruleFork c2e230.1.size).2 c2e230 = true := by
  decide +kernel

/-- Cut subtree 231 of a hubcap search of the hub size 8 presentation. -/
def c2e231 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.left])

theorem c2e231_ok :
    c2At c2e231.1.size theRedpart (theDruleFork c2e231.1.size).1
      (theDruleFork c2e231.1.size).2 c2e231 = true := by
  decide +kernel

/-- Cut subtree 232 of a hubcap search of the hub size 8 presentation. -/
def c2e232 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .left])

theorem c2e232_ok :
    c2At c2e232.1.size theRedpart (theDruleFork c2e232.1.size).1
      (theDruleFork c2e232.1.size).2 c2e232 = true := by
  decide +kernel

/-- Cut subtree 233 of a hubcap search of the hub size 8 presentation. -/
def c2e233 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .left])

theorem c2e233_ok :
    c2At c2e233.1.size theRedpart (theDruleFork c2e233.1.size).1
      (theDruleFork c2e233.1.size).2 c2e233 = true := by
  decide +kernel

/-- Cut subtree 234 of a hubcap search of the hub size 8 presentation. -/
def c2e234 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .left])

theorem c2e234_ok :
    c2At c2e234.1.size theRedpart (theDruleFork c2e234.1.size).1
      (theDruleFork c2e234.1.size).2 c2e234 = true := by
  decide +kernel

/-- Cut subtree 235 of a hubcap search of the hub size 8 presentation. -/
def c2e235 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .left])

theorem c2e235_ok :
    c2At c2e235.1.size theRedpart (theDruleFork c2e235.1.size).1
      (theDruleFork c2e235.1.size).2 c2e235 = true := by
  decide +kernel

/-- Cut subtree 236 of a hubcap search of the hub size 8 presentation. -/
def c2e236 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .left])

theorem c2e236_ok :
    c2At c2e236.1.size theRedpart (theDruleFork c2e236.1.size).1
      (theDruleFork c2e236.1.size).2 c2e236 = true := by
  decide +kernel

/-- Cut subtree 237 of a hubcap search of the hub size 8 presentation. -/
def c2e237 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .left])

theorem c2e237_ok :
    c2At c2e237.1.size theRedpart (theDruleFork c2e237.1.size).1
      (theDruleFork c2e237.1.size).2 c2e237 = true := by
  decide +kernel

/-- Cut subtree 238 of a hubcap search of the hub size 8 presentation. -/
def c2e238 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .left])

theorem c2e238_ok :
    c2At c2e238.1.size theRedpart (theDruleFork c2e238.1.size).1
      (theDruleFork c2e238.1.size).2 c2e238 = true := by
  decide +kernel

/-- Cut subtree 239 of a hubcap search of the hub size 8 presentation. -/
def c2e239 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .left])

theorem c2e239_ok :
    c2At c2e239.1.size theRedpart (theDruleFork c2e239.1.size).1
      (theDruleFork c2e239.1.size).2 c2e239 = true := by
  decide +kernel

/-- Cut subtree 240 of a hubcap search of the hub size 8 presentation. -/
def c2e240 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e240_ok :
    c2At c2e240.1.size theRedpart (theDruleFork c2e240.1.size).1
      (theDruleFork c2e240.1.size).2 c2e240 = true := by
  decide +kernel

/-- Cut subtree 241 of a hubcap search of the hub size 8 presentation. -/
def c2e241 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e241_ok :
    c2At c2e241.1.size theRedpart (theDruleFork c2e241.1.size).1
      (theDruleFork c2e241.1.size).2 c2e241 = true := by
  decide +kernel

/-- Cut subtree 242 of a hubcap search of the hub size 8 presentation. -/
def c2e242 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e242_ok :
    c2At c2e242.1.size theRedpart (theDruleFork c2e242.1.size).1
      (theDruleFork c2e242.1.size).2 c2e242 = true := by
  decide +kernel

/-- Cut subtree 243 of a hubcap search of the hub size 8 presentation. -/
def c2e243 : Part × ℕ × ℤ × List C2Dir :=
  ((.cons .pr89 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59 (.cons .pr55 .pr59 (.cons .pr69 .pr59
    (.cons .pr55 .pr59 (.cons .pr67 .pr59 (.cons .pr69 .pr59 .nil)))))))), 2, 6, [.right, .right,
    .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left])

theorem c2e243_ok :
    c2At c2e243.1.size theRedpart (theDruleFork c2e243.1.size).1
      (theDruleFork c2e243.1.size).2 c2e243 = true := by
  decide +kernel

/-- The cut subtrees of part 3. -/
def cut3Entries : List (Part × ℕ × ℤ × List C2Dir) :=
  [c2e158, c2e159, c2e160, c2e161, c2e162, c2e163, c2e164, c2e165, c2e166, c2e167, c2e168, c2e169,
    c2e170, c2e171, c2e172, c2e173, c2e174, c2e175, c2e176, c2e177, c2e178, c2e179, c2e180, c2e181,
    c2e182, c2e183, c2e184, c2e185, c2e186, c2e187, c2e188, c2e189, c2e190, c2e191, c2e192, c2e193,
    c2e194, c2e195, c2e196, c2e197, c2e198, c2e199, c2e200, c2e201, c2e202, c2e203, c2e204, c2e205,
    c2e206, c2e207, c2e208, c2e209, c2e210, c2e211, c2e212, c2e213, c2e214, c2e215, c2e216, c2e217,
    c2e218, c2e219, c2e220, c2e221, c2e222, c2e223, c2e224, c2e225, c2e226, c2e227, c2e228, c2e229,
    c2e230, c2e231, c2e232, c2e233, c2e234, c2e235, c2e236, c2e237, c2e238, c2e239, c2e240, c2e241,
    c2e242, c2e243]

theorem cut3Entries_ok : ∀ e ∈ cut3Entries,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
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
  refine List.forall_mem_cons.2 ⟨c2e221_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e222_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e223_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e224_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e225_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e226_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e227_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e228_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e229_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e230_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e231_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e232_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e233_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e234_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e235_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e236_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e237_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e238_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e239_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e240_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e241_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e242_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨c2e243_ok, ?_⟩
  exact fun _ hg => absurd hg List.not_mem_nil

end MetaMathlibExt.FourColor.Present8
