/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FactorizationLengthsOfPowersOfFifteen

open MetaMathlibExt

example : ∃ l : List (Zsqrtd (-14)), (∀ a ∈ l, Irreducible a) ∧
    l.prod = 15 ^ 3 ∧ l.length = 4 := by
  apply ((all_irreducible_factorization_lengths_of_powers_of_fifteen_in_the_minus_fourteen_order
    3).2.2.2 4).mpr
  exact ⟨1, by decide, rfl⟩

example (l : List (Zsqrtd (-14))) (h : ∀ a ∈ l, Irreducible a) (p : l.prod = 15 ^ 3) :
    l.length ≠ 5 := by
  intro e
  obtain ⟨j, hj, H⟩ :=
    ((all_irreducible_factorization_lengths_of_powers_of_fifteen_in_the_minus_fourteen_order
      3).2.2.2 5).mp ⟨l, h, p, e⟩
  omega
