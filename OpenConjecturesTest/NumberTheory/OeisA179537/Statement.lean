/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA179537.Statement
import Mathlib.Tactic.NormNum

open OpenConjectures.NumberTheory.OeisA179537

/-- Literal sequence values detect indexing, coefficient and sign errors. -/
example : a 0 = 1 := by decide +kernel
example : a 1 = 1 := by decide +kernel
example : a 2 = -63 := by decide +kernel
example : a 3 = -575 := by decide +kernel
example : a 4 = 6913 := by decide +kernel

/-- Source-domain instances exercise the claim and excluded boundaries. -/
example (h : splitPrimeCongruence) :
    (∑ k ∈ Finset.range 11, (-1 : ℤ) ^ k * a k) ≡ -6 [ZMOD (121 : ℤ)] := by
  let : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
  let : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  have hl : legendreSym 7 11 = 1 := by decide +kernel
  exact h 11 hl 2 1 (by decide +kernel)
example (h : inertPrimeCongruence) :
    (∑ k ∈ Finset.range 3, (-1 : ℤ) ^ k * a k) ≡ 0 [ZMOD (9 : ℤ)] := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  apply h 3
  decide +kernel
example (h : weightedSumDivisibility) :
    (3 : ℤ) ∣ ∑ k ∈ Finset.range 3, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k) :=
  h 3 (by decide +kernel)
example (h : weightedPrimeCongruence) :
    (∑ k ∈ Finset.range 7, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k)) ≡
      112 [ZMOD (49 : ℤ)] := by
  let : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  have ht := h 7
  have hl : legendreSym 7 7 = 0 := by decide +kernel
  simpa [hl] using ht
example (h : weightedPrimeCongruence) :
    (∑ k ∈ Finset.range 2, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k)) ≡
      74 [ZMOD (4 : ℤ)] := by
  let : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  let : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  have ht := h 2
  have hl : legendreSym 7 2 = 1 := by decide +kernel
  simpa [hl] using ht
example : (∑ k ∈ Finset.range 3, (-1 : ℤ) ^ k * a k) = -63 := by decide +kernel
