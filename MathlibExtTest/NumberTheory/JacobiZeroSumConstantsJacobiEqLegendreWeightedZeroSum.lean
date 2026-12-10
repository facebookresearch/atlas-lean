/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreWeightedZeroSum
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum

/-!
# Tests for Jacobi–Legendre weighted zero sums

The word `[1, 11, 13]` modulo `1001`, with distinguished prime `7`, has exactly one
unit modulo `143` and only two coprime terms at each prime of `143`.
The word `[1, 1, 1]` modulo `77`, again with distinguished prime `7`, has three
units modulo `11`. These exercise the two alternatives separately.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Lemma 32
(`jis-2024-24.1.7-lem-32`).
-/

namespace MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreWeightedZeroSum

open MetaMathlibExt

example : HasWeightedZeroSum (jacobiEqSet 1001 7) (![1, 11, 13] : Fin 3 → ZMod 1001) := by
  apply jacobi_eq_legendre_weighted_zero_sum 1001 7 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · left
    simp only [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.isUnit_iff_coprime]
    decide +kernel

example :
    (Finset.univ.filter fun i : Fin 3 =>
      IsUnit (ZMod.castHom (by decide +kernel : 143 ∣ 1001) (ZMod 143)
        (![1, 11, 13] i : ZMod 1001))).card = 1 ∧
    ¬ ∃ p ∈ (143 : ℕ).primeFactors,
      3 ≤ (Finset.univ.filter fun i : Fin 3 =>
        Nat.Coprime (![1, 11, 13] i : ZMod 1001).val p).card := by
  decide +kernel

example : HasWeightedZeroSum (jacobiEqSet 77 7) (![1, 1, 1] : Fin 3 → ZMod 77) := by
  apply jacobi_eq_legendre_weighted_zero_sum 77 7 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · right
    exact ⟨11, by decide +kernel, by decide +kernel⟩

example :
    (Finset.univ.filter fun i : Fin 3 =>
      IsUnit (ZMod.castHom (by decide +kernel : 11 ∣ 77) (ZMod 11)
        (![1, 1, 1] i : ZMod 77))).card = 3 ∧
    (∑ i : Fin 3, (![1, 1, 1] i : ZMod 77)) ≠ 0 := by
  decide +kernel

end MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreWeightedZeroSum
