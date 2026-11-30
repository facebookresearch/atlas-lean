/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.CarmichaelNumber
import MathlibExt.NumberTheory.PolygonalNumber
import MathlibExt.NumberTheory.PracticalNumber
import OpenConjectures.NumberTheory.OeisA000040.Statement
import OpenConjectures.NumberTheory.OeisA41.Statement
import OpenConjectures.NumberTheory.OeisA63880.Statement
import OpenConjectures.NumberTheory.PellNumberPrimesInfinite.Statement

/-! Import and computation checks for the additional source-attributed statements. -/

open OpenConjectures.NumberTheory
open scoped BigOperators

#check (OeisA000040.conjecture : Prop)
#check (OeisA41.noPowerPartitionNumber : Prop)
#check (PellNumberPrimesInfinite.infinite_pellNumber_primes : Prop)

example : OeisA000040.a 0 = 0 := rfl
example : PellNumberPrimesInfinite.pellNumber 0 = 0 := rfl
example : PellNumberPrimesInfinite.pellNumber 1 = 1 := rfl
example : PellNumberPrimesInfinite.pellNumber 5 = 29 := by decide
example : Nat.IsPerfectPower 4 := ⟨2, 2, by decide, by decide, by decide⟩

-- Check the definitions used from providers whose files also gained unrelated lemmas.
example (s n : ℕ) : Nat.polygonalNumber s n = (s - 2) * Nat.choose n 2 + n := rfl
example (n : ℕ) : Nat.IsCarmichaelNumber n ↔
    1 < n ∧ ¬n.Prime ∧ ∀ a : ℕ, a ^ n ≡ a [MOD n] := Iff.rfl
example (n : ℕ) : MetaMathlibExt.IsPracticalNumber n ↔
    0 < n ∧ ∀ m, 1 ≤ m → m ≤ n →
      ∃ s : Finset ℕ, s ⊆ n.divisors ∧ ∑ x ∈ s, x = m := Iff.rfl

-- Importing a proposition definition supplies no proof of that proposition.
#check_failure (show OeisA000040.conjecture from OeisA000040.conjecture)
#check_failure (show OeisA41.noPowerPartitionNumber from OeisA41.noPowerPartitionNumber)
