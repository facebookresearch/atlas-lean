/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclotomicNongaloisPrimeDegree

#print axioms IntermediateField.cyclotomic_irreducible_over_nongalois_prime_degree

open Polynomial Module IsCyclotomicExtension

-- At `n = 1` the automorphism group is trivial and every exponent representative is zero.
example {L : Type*} [Field L] [CharZero L] (E : IntermediateField ℚ L)
    (hp : (finrank ℚ E).Prime) (hn : ¬IsGalois ℚ E) [IsCyclotomicExtension {1} E L] :
    finrank E L = 1 ∧ (∀ σ : L ≃ₐ[E] L, σ = 1) ∧
      ∃ e : (L ≃ₐ[E] L) ≃* (ZMod 1)ˣ, ∀ σ, (e σ).val.val = 0 := by
  obtain ⟨-, hd, e, -⟩ :=
    IntermediateField.cyclotomic_irreducible_over_nongalois_prime_degree E hp hn 1
  exact ⟨by simpa using hd, fun σ => e.injective (Subsingleton.elim _ _),
    e, fun σ => Fin.val_eq_zero _⟩

-- A cubic non-Galois base at `n = 7`: the base degree 3 and `φ(7) = 6` are not coprime, and the
-- degree and the automorphism count are still 6.
example {L : Type*} [Field L] [CharZero L] (E : IntermediateField ℚ L)
    (h3 : finrank ℚ E = 3) (hn : ¬IsGalois ℚ E) [IsCyclotomicExtension {7} E L] :
    Irreducible (cyclotomic 7 E) ∧ finrank E L = 6 ∧ Nat.card (L ≃ₐ[E] L) = 6 := by
  obtain ⟨hi, hd, e, -⟩ :=
    IntermediateField.cyclotomic_irreducible_over_nongalois_prime_degree E
      (h3 ▸ Nat.prime_three) hn 7
  refine ⟨hi, by rw [hd]; decide, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide
