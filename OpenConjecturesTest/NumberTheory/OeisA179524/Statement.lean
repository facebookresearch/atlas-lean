/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA179524.Statement
import Mathlib.Tactic.NormNum

open OpenConjectures.NumberTheory.OeisA179524

/-- Literal sequence values detect indexing, coefficient and sign errors. -/
example : a 0 = 1 := by decide +kernel
example : a 1 = 1 := by decide +kernel
example : a 2 = -15 := by decide +kernel
example : a 3 = -143 := by decide +kernel
example : a 4 = 1 := by decide +kernel

/-- Source-domain instances exercise the claim and excluded boundaries. -/
example (h : splitResidueCongruence) :
    (∑ k ∈ Finset.range 29, a k) ≡ -22 [ZMOD (841 : ℤ)] :=
  h 29 (by decide +kernel) (by decide +kernel) 3 2 (by decide +kernel)
example (h : doubledPrimeCongruence) :
    (∑ k ∈ Finset.range 3, a k) ≡ -4 [ZMOD (9 : ℤ)] :=
  h 3 (by decide +kernel) (by decide +kernel) 1 1 (by decide +kernel)
example (h : inertResidueCongruence) :
    (∑ k ∈ Finset.range 11, a k) ≡ 0 [ZMOD (121 : ℤ)] :=
  h 11 (by decide +kernel) (by decide +kernel)
example (h : weightedSumDivisibility) :
    (3 : ℤ) ∣ ∑ k ∈ Finset.range 3, ((20 * (k : ℤ) + 17) * a k) :=
  h 3 (by decide +kernel)
example (h : weightedPrimeCongruence) :
    (∑ k ∈ Finset.range 3, ((20 * (k : ℤ) + 17) * a k)) ≡ -9 [ZMOD (9 : ℤ)] := by
  let : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  have ht := h 3 (by decide +kernel)
  have hl : legendreSym 3 (-1) = -1 := by decide +kernel
  simpa [hl] using ht
example : (∑ k ∈ Finset.range 3, a k) = -13 := by decide +kernel
example : (∑ k ∈ Finset.range 3, (20 * (k : ℤ) + 17) * a k) = -801 := by decide +kernel
