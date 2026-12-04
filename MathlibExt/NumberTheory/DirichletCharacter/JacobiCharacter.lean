/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The Jacobi symbol as a Dirichlet character

The Jacobi symbol with a fixed positive denominator gives a quadratic Dirichlet character.

The construction is adapted from the Formal-Math repository's formalization of Leo Goldmakher and Youness Lamzouri,
*Large even order character sums*, arXiv:1205.3525v2 (2012).
-/

namespace DirichletCharacter

private theorem jacobiSym_eq_of_intCast_eq {q : ℕ} {a b : ℤ} (h : (a : ZMod q) = b) :
    jacobiSym a q = jacobiSym b q :=
  jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' a b q).mp h)

/-- The complex Dirichlet character `a ↦ (a/q)` for the fixed positive denominator `q`,
using Mathlib's Jacobi symbol also at even denominators. -/
@[expose] public noncomputable def jacobiCharacter (q : ℕ) [NeZero q] : DirichletCharacter ℂ q where
  toFun a := (jacobiSym a.val q : ℂ)
  map_one' := by
    have h : jacobiSym ((1 : ZMod q).val : ℤ) q = jacobiSym 1 q :=
      jacobiSym_eq_of_intCast_eq (by simp)
    rw [h, jacobiSym.one_left, Int.cast_one]
  map_mul' a b := by
    have h : jacobiSym ((a * b).val : ℤ) q = jacobiSym ((a.val : ℤ) * b.val) q :=
      jacobiSym_eq_of_intCast_eq (by simp)
    rw [h, jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' a ha := by
    have hc : ¬a.val.Coprime q := by
      rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    have h := jacobiSym.eq_zero_iff_not_coprime.mpr ((Int.gcd_natCast_natCast a.val q).trans_ne hc)
    rw [h, Int.cast_zero]

/-- On integer representatives the Jacobi character evaluates to the Jacobi symbol. -/
@[simp] public theorem jacobiCharacter_intCast (q : ℕ) [NeZero q] (a : ℤ) :
    jacobiCharacter q (a : ZMod q) = (jacobiSym a q : ℂ) := by
  change (jacobiSym (a : ZMod q).val q : ℂ) = _
  congr 1
  exact jacobiSym_eq_of_intCast_eq (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])

/-- On natural representatives the Jacobi character evaluates to the Jacobi symbol. -/
@[simp] public theorem jacobiCharacter_natCast (q : ℕ) [NeZero q] (a : ℕ) :
    jacobiCharacter q (a : ZMod q) = (jacobiSym a q : ℂ) := by
  simpa only [Int.cast_natCast] using jacobiCharacter_intCast q (a : ℤ)

/-- The Jacobi character has values in `{0, 1, -1}`. -/
public theorem isQuadratic_jacobiCharacter (q : ℕ) [NeZero q] : (jacobiCharacter q).IsQuadratic := by
  intro a
  change (jacobiSym a.val q : ℂ) = 0 ∨ (jacobiSym a.val q : ℂ) = 1 ∨ (jacobiSym a.val q : ℂ) = -1
  rcases jacobiSym.trichotomy a.val q with h | h | h <;> simp only [h, Int.cast_zero, Int.cast_one,
    Int.cast_neg, or_true, true_or]

end DirichletCharacter
