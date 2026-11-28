/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GenusCharacters
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Tests for Gauss's genus characters
-/

set_option autoImplicit false

@[expose] public section

namespace GenusCharactersTest

open MetaMathlibExt BinaryQuadraticForm BinaryQuadraticForm.FormClass

theorem isFundamental_neg_fiftysix : IsFundamentalDiscriminant (-56) := by
  refine Or.inr ⟨-14, by norm_num, ?_, by norm_num⟩
  rw [← Int.squarefree_natAbs, show (-14 : ℤ).natAbs = 2 * 7 by rfl]
  exact Nat.squarefree_mul_iff.2 ⟨by norm_num, Nat.prime_two.squarefree,
    (by decide : Nat.Prime 7).squarefree⟩

instance : Fact (¬ IsSquare (-56 : ℤ)) := ⟨by rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]⟩

instance : Fact ((-56 : ℤ) % 4 = 0 ∨ (-56 : ℤ) % 4 = 1) := ⟨by decide⟩

/-- Knapp's example of discriminant $-56$: $x^2 + 14y^2$ and $3x^2 + 2xy + 5y^2$ are in different
genera, as $\left(\frac{1}{7}\right) = 1$ and $\left(\frac{3}{7}\right) = -1$. -/
example : ¬ RatProperlyEquivalent (toRat (1, 0, 14)) (toRat (3, 2, 5)) := by
  rw [ratProperlyEquivalent_iff_genusChar_eq (D := -56) (by norm_num)
    isFundamental_neg_fiftysix (by norm_num [discrim]) (by norm_num [discrim]) one_pos
    (by norm_num) (x := 1) (y := 0) (x' := 1) (y' := 0)
    (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
    (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))]
  intro h
  have h7 := h 7 (Nat.mem_primeFactors.2 ⟨by decide, by decide, by decide⟩)
  norm_num [genusChar] at h7

#check @genusChar_eq_of_values
#check @genusCharacter_eq
#check @genusCharacter_mul
#check @genusCharacterHom
#check @ker_genusCharacterHom
#check @sameGenus_iff_genusCharacter_eq
#check @ratProperlyEquivalent_iff_genusChar_eq
#check @nat_card_range_genusCharacterHom
#check @prod_genusCharacter_eq_one

end GenusCharactersTest
