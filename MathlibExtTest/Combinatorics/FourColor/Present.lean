/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourColor.PresentData

/-! # Kernel evaluation of the presentation checker

The rule data, the part reducibility search and the script checker, evaluated by the kernel. -/

namespace MetaMathlibExt.FourColor

example : baseDrules.length = 38 := by decide +kernel

/-- A hub of arity 5 with three consecutive spokes of arity 5, a part of the hub size 5
presentation. -/
def threeFives : Part :=
  .cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr55 .pr59 (.cons .pr59 .pr59
    (.cons .pr59 .pr59 .nil))))

example : theRedpart threeFives = true := by decide +kernel

example : theRedpart (Part.pcons_ 5) = false := by decide +kernel

example : checkScript theRedpart theDruleFork [] [] [] threeFives threeFives .reducible = true := by
  decide +kernel

example : checkScript theRedpart theDruleFork [] [] [] (Part.pcons_ 5) (Part.pcons_ 5)
    .reducible = false := by
  decide +kernel

/-- A hole table with one goal. -/
def oneHole : List ScriptGoal := [([], Part.pcons_ 5, threeFives)]

example : checkScript theRedpart theDruleFork oneHole [] [] (Part.pcons_ 5) threeFives
    (.hole 0) = true := by
  decide +kernel

example : checkScript theRedpart theDruleFork oneHole [] [] (Part.pcons_ 5) (Part.pcons_ 5)
    (.hole 0) = false := by
  decide +kernel

example : checkScript theRedpart theDruleFork oneHole [] [] (Part.pcons_ 5) threeFives
    (.hole 1) = false := by
  decide +kernel

end MetaMathlibExt.FourColor
