/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticReciprocityFactorsOfCyclotomicTwentyOne

import Mathlib.Tactic

open MetaMathlibExt Polynomial IntermediateField

example (L : Type*) [Field L] [CharZero L] [Algebra ℚ L] [IsCyclotomicExtension {21} ℚ L] :
    let z := IsCyclotomicExtension.zeta 21 ℚ L
    let G (x : L) := ∑ a ∈ Finset.range 21, (jacobiSym a 21 : L) * x ^ a
    G (z ^ 5) = G z ∧ G (z ^ 11) = -G z := by
  intro z G
  have result := oriented_quadratic_gauss_factors_twenty_one z
    (IsCyclotomicExtension.zeta_spec 21 ℚ L)
  have H := result.2.2.2.2.2.2
  have A := (H 5 (by decide)).1
  have B := (H 11 (by decide)).1
  rw [show jacobiSym (5 : ℕ) 21 = 1 by norm_num] at A
  rw [show jacobiSym (11 : ℕ) 21 = -1 by norm_num] at B
  exact ⟨by simpa only [Int.cast_one, one_mul] using A,
    by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using B⟩

example [Fact (Nat.Prime 11)] (R : Type*) [Field R] [Algebra (ZMod 11) R] [CharP R 11]
    (z : R) (hz : IsPrimitiveRoot z 21) :
    let G := ∑ a ∈ Finset.range 21, (jacobiSym a 21 : R) * z ^ a
    Nat.card (ZMod 11)⟮G⟯ = 121 := by
  have H := (frobenius_quadratic_sextic_factors_twenty_one 11 (by decide) (by decide) z hz).2.2.1
  rw [show jacobiSym (11 : ℕ) 21 = -1 by norm_num] at H
  norm_num at H
  exact H
