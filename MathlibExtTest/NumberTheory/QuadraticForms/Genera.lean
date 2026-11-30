/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Genera

/-!
# Tests for genera of binary quadratic forms
-/

set_option autoImplicit false

@[expose] public section

namespace GeneraTest

open BinaryQuadraticForm BinaryQuadraticForm.FormClass

/-- Knapp's example: $x^2 + 14y^2$ and $2x^2 + 7y^2$ are properly equivalent over $\mathbb{Q}$,
both taking the value $1$ (the second at $(1/3, 1/3)$). -/
example : RatProperlyEquivalent (toRat (1, 0, 14)) (toRat (2, 0, 7)) :=
  ratProperlyEquivalent_of_eval_eq (by simp [ratDisc, discrim, toRat]; norm_num) one_ne_zero
    (x := 1) (y := 0) (x' := 1 / 3) (y' := 1 / 3) (by simp [ratEval, toRat])
    (by simp [ratEval, toRat]; norm_num)

/-- $-56$ is a fundamental discriminant, and there are $2^{2 - 1} = 2$ genera of positive definite
forms of discriminant $-56$. -/
example [Fact (¬ IsSquare (-56 : ℤ))] [Fact ((-56 : ℤ) % 4 = 0 ∨ (-56 : ℤ) % 4 = 1)] :
    Nat.card (posDefSubgroup (-56) (Int.negSucc_lt_zero 55) ⧸
      (principalGenus (-56)).subgroupOf (posDefSubgroup (-56) (Int.negSucc_lt_zero 55))) = 2 := by
  have hfund : MetaMathlibExt.IsFundamentalDiscriminant (-56) := by
    refine Or.inr ⟨-14, by norm_num, ?_, by norm_num⟩
    rw [← Int.squarefree_natAbs, show (-14 : ℤ).natAbs = 2 * 7 by rfl]
    exact Nat.squarefree_mul_iff.2 ⟨by norm_num, Nat.prime_two.squarefree,
      (by decide : Nat.Prime 7).squarefree⟩
  rw [nat_card_genera (by omega) hfund]
  rw [show (-56 : ℤ).natAbs = 2 ^ 3 * 7 by rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    (by decide : Nat.Prime 7).primeFactors]
  decide

#check @ratProperlyEquivalent_of_eval
#check @sameGenus_iff_ratValues_eq
#check @mul_mem_ratValues
#check @sameGenus_iff_inv_mul_mem
#check @mem_principalGenus_iff
#check @principalGenus_le_posDefSubgroup
#check @nat_card_genera
#check @gcd_eq_one_of_isFundamentalDiscriminant

end GeneraTest
