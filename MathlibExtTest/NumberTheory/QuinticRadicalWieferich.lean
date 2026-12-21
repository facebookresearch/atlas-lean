/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuinticRadicalWieferich
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

#print axioms NumberField.quintic_radical_wieferich_missing_integer_iff

open Polynomial

namespace QuinticRadicalWieferichTest

-- `X^5 - a` is irreducible over `ℚ` when `a` is not a fifth power modulo `11`.
private lemma irr (a : ℤ) (h : ∀ n : ZMod 11, n ^ 5 ≠ a) : Irreducible (X ^ 5 - C (a : ℚ)) := by
  refine irreducible_X_pow_sub_C_of_prime (by norm_num) fun q hq => ?_
  have I : IsIntegral ℤ q := ⟨X ^ 5 - C a, monic_X_pow_sub_C _ (by norm_num), by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, hq]; simp⟩
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp I
  rw [eq_intCast] at hn; rw [← hn] at hq
  have e : n ^ 5 = a := by exact_mod_cast hq
  exact h n (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 11) e)

-- The positive branch: `a = -7` satisfies the congruence.
example {L : Type*} [Field L] [CharZero L] (t : L) (ht : t ^ 5 = ((-7 : ℤ) : L)) :
    (t - ((-7 : ℤ) : L)) ^ 4 / 5 ∉ Algebra.adjoin ℤ {t} ∧
      IsIntegral ℤ ((t - ((-7 : ℤ) : L)) ^ 4 / 5) := by
  have H := NumberField.quintic_radical_wieferich_missing_integer_iff (-7) t (by decide) ht
    (irr (-7) (by decide))
  exact ⟨H.1, H.2.1.mpr (by norm_num)⟩

-- The negative branch: for `a = 2` the element is not integral, and it is still outside `ℤ[t]`.
example {L : Type*} [Field L] [CharZero L] (t : L) (ht : t ^ 5 = ((2 : ℤ) : L)) :
    (t - ((2 : ℤ) : L)) ^ 4 / 5 ∉ Algebra.adjoin ℤ {t} ∧
      ¬ IsIntegral ℤ ((t - ((2 : ℤ) : L)) ^ 4 / 5) := by
  have H := NumberField.quintic_radical_wieferich_missing_integer_iff 2 t (by decide) ht
    (irr 2 (by decide))
  exact ⟨H.1, fun h => absurd (H.2.1.mp h) (by norm_num)⟩

end QuinticRadicalWieferichTest
