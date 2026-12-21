/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NegationAndTheMinimalTernaryPadicTailsOfTwoFifths

open PadicInt MetaMathlibExt

example : ∃ a : ℤ_[3], 5*a = -2 ∧ (-a).padicDigit 2 = 2 := by
  obtain ⟨a,A,_,_,P,_⟩ := negation_and_the_minimal_ternary_padic_tails_of_two_fifths.2
  exact ⟨a,A,(P 2).trans (by decide)⟩
