/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ExactSingletonSurvivorTotals
import Mathlib.Tactic

/-! # Attainable post-deletion totals of unique-neighbor bins

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10(1), p. 126. Vadhan calls an endpoint of exactly one selected incidence a unique neighbor. The integral survivor spectrum with exact singleton count is derived here. -/

namespace ExactSingletonSurvivorTotalsTest
open MathlibExt.Combinatorics.ExactSingletonSurvivorTotals

example : ¬attainable (fun _ ↦ 2) 2 1 4 := by
  rw [spectrum (fun _ ↦ 2) (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl) 2 1]
  rintro ⟨v,h,_,t⟩; omega

end ExactSingletonSurvivorTotalsTest
