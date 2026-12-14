/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.ChineseRemainderComaximal
import Mathlib.Tactic.FinCases

/-!
# Tests for the Chinese remainder theorem for pairwise comaximal ideals

The ideals `(2)` and `(3)` of `ℤ` are comaximal, so their intersection is their product and
`ℤ/(6)` is the product of `ℤ/(2)` and `ℤ/(3)`.
-/

namespace MathlibExtTest.RingTheory.ChineseRemainderComaximal

open MetaMathlibExt

private theorem comaximal_two_three :
    ∀ i j : Fin 2, i ≠ j →
      (![Ideal.span {2}, Ideal.span {3}] : Fin 2 → Ideal ℤ) i ⊔
        (![Ideal.span {2}, Ideal.span {3}] : Fin 2 → Ideal ℤ) j = ⊤ := by
  have h23 : Ideal.span {(2 : ℤ)} ⊔ Ideal.span {3} = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_span_singleton_iff 2 3).mpr
      ⟨-1, 1, by norm_num⟩)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [sup_comm]

example : (⨅ i, (![Ideal.span {2}, Ideal.span {3}] : Fin 2 → Ideal ℤ) i) =
    ∏ i, (![Ideal.span {2}, Ideal.span {3}] : Fin 2 → Ideal ℤ) i :=
  (chineseRemainder_comaximal _ comaximal_two_three).1

example : ∃ e : ℤ ⧸ (∏ i, (![Ideal.span {2}, Ideal.span {3}] : Fin 2 → Ideal ℤ) i) ≃+*
    ((i : Fin 2) → ℤ ⧸ (![Ideal.span {2}, Ideal.span {3}] : Fin 2 → Ideal ℤ) i),
    ∀ x : ℤ, e (Ideal.Quotient.mk _ x) = fun _ => Ideal.Quotient.mk _ x :=
  (chineseRemainder_comaximal _ comaximal_two_three).2

end MathlibExtTest.RingTheory.ChineseRemainderComaximal
