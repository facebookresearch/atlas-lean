/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.ResidueBlockCoordinates
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open MathlibExt.Combinatorics.Coding.ResidueBlock Polynomial Finset

namespace MathlibExtTest.Combinatorics.Coding.ResidueBlockCoordinates

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- The second ordinary derivative is two, not the quadratic Taylor coefficient one.
-- The inverse at α=2 therefore returns (X−2)² rather than 2(X−2)².
example : let h := jet_factorials_ne_zero (ZMod 5) (p := 5) (by decide : 3 ≤ 5)
    ((jetEquiv 2 h).symm ![0, 0, 2]).val = (X - C 2) ^ 2 := by
  intro h
  rw [(jet_coordinates 2 h 0).2.2]
  have hx : (2 : ZMod 5) / (1 + 1) = 1 := by
    rw [show (1 : ZMod 5) + 1 = 2 by decide, div_self (by decide : (2 : ZMod 5) ≠ 0)]
  simp [Fin.sum_univ_succ, Nat.factorial_succ, hx]

-- A quartic is reduced modulo a cubic; all three ordinary derivative values are retained.
example : let h := jet_factorials_ne_zero (ZMod 5) (p := 5) (by decide : 3 ≤ 5)
    jetEquiv 1 h (jetRemainder (X ^ 4) 1 3) = ![1, 4, 2] := by
  intro h
  rw [(jet_coordinates 1 h (X ^ 4)).2.1]
  funext i
  fin_cases i <;> norm_num [Function.iterate_succ_apply', derivative_pow, derivative_mul]
  decide

-- Nontrivial split block: X² takes values 1 and 4 at nodes 1 and 2. The remainder
-- modulo their nodal quadratic is the actual interpolating line 3X−2.
example : let b : Fin 2 → ZMod 5 := ![1, 2]
    (splitRemainder (X ^ 2) b).val = C 3 * X - C 2 := by
  intro b
  have hb : Function.Injective b := by
    intro i j; exact (show ∀ i j, b i = b j → i = j by dsimp [b]; decide) i j
  change X ^ 2 %ₘ _ = _
  rw [(split_coordinates b hb (X ^ 2)).2]
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ hb.injOn
  · apply (degree_sub_le ..).trans_lt (max_lt ?_ ?_)
    · rw [degree_C_mul_X (by decide), card_univ, Fintype.card_fin]; decide
    · rw [degree_C (by decide), card_univ, Fintype.card_fin]; decide
  · intro i _
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow]
    revert i; dsimp [b]; decide

/-- **Failure beyond the characteristic.** At zero over the binary field and block length
three, $X^2$ and zero have distinct remainders modulo $X^3$ but identical ordinary derivative
values of orders zero, one and two.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(3), p. 110. The exercise asks about
repeated-node derivative blocks; the binary length-three example distinguishing ordinary jets
from remainders above the characteristic is supplied here. -/
public theorem binary_collision :
    jetRemainder (X ^ 2 : (ZMod 2)[X]) 0 3 ≠ jetRemainder 0 0 3 ∧
      ∀ j : Fin 3, ((derivative^[j.val]) (X ^ 2 : (ZMod 2)[X])).eval 0 =
        ((derivative^[j.val]) (0 : (ZMod 2)[X])).eval 0 := by
  constructor
  · intro he
    have hh := congrArg Subtype.val he
    change X ^ 2 %ₘ (X - C 0) ^ 3 = (0 : (ZMod 2)[X]) %ₘ (X - C 0) ^ 3 at hh
    simp only [C_0, sub_zero, zero_modByMonic] at hh
    have hd : (X ^ 2 : (ZMod 2)[X]).degree < (X ^ 3 : (ZMod 2)[X]).degree := by
      rw [degree_X_pow, degree_X_pow]; decide
    rw [(modByMonic_eq_self_iff ((monic_X (R := ZMod 2)).pow 3)).mpr hd] at hh
    exact pow_ne_zero _ X_ne_zero hh
  · intro j
    fin_cases j <;> norm_num [Function.iterate_succ_apply', derivative_pow]
    decide

end MathlibExtTest.Combinatorics.Coding.ResidueBlockCoordinates
