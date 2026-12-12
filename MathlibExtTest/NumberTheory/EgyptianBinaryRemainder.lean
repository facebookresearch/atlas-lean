/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianBinaryRemainder

open Finset MathlibExt.NumberTheory

example : ∃ S : Finset ℕ, (∀ d ∈ S, d ≤ 529) ∧ ∑ d ∈ S, (1 : ℚ) / d = 18 / 23 := by
  obtain ⟨S, hS, he⟩ := exists_egyptian_binary_remainder 18 23 (by decide) (by decide)
  exact ⟨S, fun d hd ↦ (hS d hd).2.1, he⟩

#print axioms exists_egyptian_binary_remainder
