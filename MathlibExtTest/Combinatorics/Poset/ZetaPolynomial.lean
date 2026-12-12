/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Poset.ZetaPolynomial

open MathlibExt.Combinatorics.Poset IncidenceAlgebra

-- The free-chain definition also covers a poset with no elements (and no endpoints).
example : zetaPolynomial (Fin 0) = 0 := by simp [zetaPolynomial]

-- Z(P,3) counts pairs u ≤ v, not triples: there are three in the two-element chain.
example : (zetaPolynomial (Fin 2)).eval 3 = 3 := by
  have h : Nat.card {f : Fin 2 → Fin 2 // Monotone f} = 3 := by
    let p (f : Fin 2 → Fin 2) := f 0 ≤ f 1
    have hp (f : Fin 2 → Fin 2) : Monotone f ↔ p f := by
      rw [Fin.monotone_iff_le_succ]
      simp [p, Fin.forall_fin_one]
    rw [Nat.card_congr (Equiv.subtypeEquivRight hp), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    decide
  have e := zetaPolynomial_eval_nat_add_two (Fin 2) 1
  rw [h] at e
  norm_num at e
  exact e

-- The endpoints cannot coincide in a zero-step multichain in this poset.
example : (zetaPolynomial (Fin 2)).eval 0 = 0 := by
  simpa [IncidenceAlgebra.one_apply] using zetaPolynomial_eval_natCast_eq_zeta_pow (P := Fin 2) 0

-- At -1 the two-element chain has value -1, but the singleton has value 1.
example : (zetaPolynomial (Fin 2)).eval (-1) = -1 := by
  rw [zetaPolynomial_eval_neg_one, mu_eq_neg_sum_Ico_of_ne (by decide)]
  have : Finset.Ico (⊥ : Fin 2) ⊤ = {⊥} := by decide
  simp [this]

example : (zetaPolynomial (Fin 1)).eval (-1) = 1 := by
  rw [zetaPolynomial_eval_neg_one]
  exact mu_self _
