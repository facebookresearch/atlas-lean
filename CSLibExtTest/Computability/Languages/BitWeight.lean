/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.BitWeight

open Cslib.Language

example (m : ℕ) : [] ∈ (onesMultipleRegex m).matches' :=
  (mem_onesMultipleRegex_iff m []).mpr (dvd_zero m)

example : (onesMultipleRegex 4).rmatch [false, true, true, false, true, true, false] = true := by
  decide

example : (onesMultipleRegex 4).rmatch [true, true, true, false] = false := by decide

example : (onesMultipleRegex 0).rmatch [false, false] = true := by decide

example : (onesMultipleRegex 0).rmatch [true] = false := by decide

private abbrev quarter : Language Bool := {w | w.length ≤ 4 * w.count true}

private theorem mem_quarter (w : List Bool) : w ∈ quarter ↔ w.length ≤ 4 * w.count true := Iff.rfl

example : [] ∈ quarter := by rw [mem_quarter]; decide
example : [false, false, false, true] ∈ quarter := by rw [mem_quarter]; decide
example : [false, false, false, false, true] ∉ quarter := by rw [mem_quarter]; decide

example (r : RegularExpression Bool) : r.matches' ≠ quarter := by
  intro h
  apply not_isRegular_quarterOnes
  change Language.IsRegular quarter
  rw [← h]
  exact IsRegular.regex r
