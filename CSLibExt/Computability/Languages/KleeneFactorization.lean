/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RegularExpressions

/-! # Sliding and denesting for Kleene star -/

public section

open scoped Computability

namespace KleeneFactorization

variable {K : Type*} [KleeneAlgebra K]

private theorem slide_le {p a b : K} (h : p * b ≤ a * p) : p * b∗ ≤ a∗ * p := by
  apply mul_kstar_le (le_mul_of_one_le_left' one_le_kstar)
  calc a∗ * p * b = a∗ * (p * b) := mul_assoc ..
       _ ≤ a∗ * (a * p) := mul_right_mono h
       _ = (a∗ * a) * p := (mul_assoc ..).symm
       _ ≤ a∗ * p := mul_left_mono kstar_mul_le_kstar

private theorem slide_ge {p a b : K} (h : a * p ≤ p * b) : a∗ * p ≤ p * b∗ := by
  apply kstar_mul_le (le_mul_of_one_le_right' one_le_kstar)
  calc a * (p * b∗) = (a * p) * b∗ := (mul_assoc ..).symm
       _ ≤ (p * b) * b∗ := mul_left_mono h
       _ = p * (b * b∗) := mul_assoc ..
       _ ≤ p * b∗ := mul_right_mono mul_kstar_le_kstar

/-- **Slide a factor across a repeated alternating product.**
In any Kleene algebra, the expression $a(ba)^*$ equals $(ab)^*a$. Multiplication need not
commute. For languages the product is concatenation and the star permits zero repetitions;
the equality holds even if either factor contains the empty word or has no words.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 2.7.4(15), pp. 56–57, states equality of the languages denoted by the
two regular expressions. Here the proof uses the order and induction axioms of Kleene algebra. -/
theorem slide (a b : K) : a * (b * a)∗ = (a * b)∗ * a :=
  le_antisymm (slide_le (mul_assoc a b a).ge) (slide_ge (mul_assoc a b a).le)

/-- **Factor the star of a sum by grouping at each right-hand letter.**
For arbitrary elements $a,b$ of a Kleene algebra, $(a+b)^*=(a^*b)^*a^*$. For languages,
any concatenation of factors from either language can be grouped into blocks consisting of
zero or more $a$ factors and a single $b$ factor, followed by a final run of $a$ factors.
This does not assert uniqueness of a parse. No exclusion of the empty word is needed.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 2.7.4(16), pp. 56–57, gives this and the exchanged factorization for
regular-expression languages. Here the equality holds in any Kleene algebra. -/
theorem denest (a b : K) : (a+b)∗ = (a∗ * b)∗ * a∗ := by
  let W := (a∗ * b)∗
  let C := (a+b)∗
  apply le_antisymm
  · apply kstar_le_of_mul_le_left
    · calc 1 = 1 * 1 := (mul_one _).symm
           _ ≤ W * a∗ := by gcongr <;> exact one_le_kstar
    · rw [mul_add, add_le_iff]
      constructor
      · rw [mul_assoc]
        exact mul_right_mono kstar_mul_le_kstar
      · rw [mul_assoc]
        exact (kstar_mul_le_kstar (a := a∗ * b)).trans (le_mul_of_one_le_right' one_le_kstar)
  · have ha : a∗ ≤ C := kstar_mono (by simp)
    have hb : b ≤ C := (show b ≤ a + b by simp).trans le_kstar
    have hprod : a∗ * b ≤ C := by
      calc _ ≤ C * C := by gcongr
           _ = C := kstar_mul_kstar _
    have hw : W ≤ C := (kstar_mono hprod).trans_eq (kstar_idem _)
    calc _ ≤ C * C := by gcongr
         _ = C := kstar_mul_kstar _

/-- **Sliding and both union-star expressions have the promised languages.**
For any two regular expressions over the same alphabet, sliding the leading factor past a
starred alternating product preserves the matched words. Repeating their union also matches
both block factorizations, with either expression chosen to end each repeated block. These
are equalities of denotations, not identities of syntax or claims about parse multiplicity.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 2.7.4(15–16), pp. 56–57, with equality interpreted as in Definition
2.7.3. Here all three comparisons use native regular-expression matching semantics. -/
theorem regex_factorizations {α : Type*} (r s : RegularExpression α) :
    (r * (s*r).star).matches' = ((r*s).star*r).matches' ∧
    (r+s).star.matches' = ((r.star*s).star*r.star).matches' ∧
    (r+s).star.matches' = ((s.star*r).star*s.star).matches' := by
  simp only [RegularExpression.matches'_add, RegularExpression.matches'_mul,
    RegularExpression.matches'_star]
  exact ⟨slide .., denest .., (congrArg KStar.kstar (add_comm _ _)).trans (denest ..)⟩

end KleeneFactorization
