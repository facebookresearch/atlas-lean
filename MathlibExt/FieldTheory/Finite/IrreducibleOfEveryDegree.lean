/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.PrimitiveElement

/-!
# Over a finite field there is a monic irreducible polynomial of every degree

Let `K` be a finite field with `q` elements and `n ≥ 1`. Then `K[X]` contains a monic irreducible
polynomial of degree `n`; every monic irreducible polynomial of degree `n` divides
`X ^ (q ^ n) - X`; `X ^ (q ^ n) - X` is separable; and every irreducible polynomial over `K` is
separable.

A field extension `L` of `K` of degree `n` exists (`FiniteField.Extension`); a primitive element
`α` of `L / K` (`Field.exists_primitive_element`) has a minimal polynomial of degree `n`. The
divisibility is `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`, the separability of
`X ^ (q ^ n) - X` is `galois_poly_separable`, and finite fields are perfect.

## Main results

* `FiniteField.exists_monic_irreducible_and_dvd_and_separable`

## References

* K. Conrad, *Finite fields*, Theorem 5.1, p. 10, with Corollary 2.3 and Theorem 2.5, p. 4,
  https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf.
-/

@[expose] public section

open Polynomial

namespace FiniteField

/-- **Over a finite field there is a monic irreducible polynomial of every degree.** Let `K` be a
finite field with `q = Nat.card K` elements and `n ≥ 1`. Then there is a monic irreducible
`f : K[X]` of degree `n`; every monic irreducible `f : K[X]` of degree `n` divides
`X ^ (q ^ n) - X`; `X ^ (q ^ n) - X` is separable; and every irreducible polynomial in `K[X]` is
separable.

Source: K. Conrad, *Finite fields*, Theorem 5.1, p. 10, the analogue over `𝔽_q` of
Corollary 2.3 and Theorem 2.5, p. 4,
https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf; the proof is derived here. -/
theorem exists_monic_irreducible_and_dvd_and_separable (K : Type*) [Field K] [Finite K] {n : ℕ}
    (hn : 1 ≤ n) :
    (∃ f : K[X], f.Monic ∧ Irreducible f ∧ f.natDegree = n) ∧
      (∀ f : K[X], f.Monic → Irreducible f → f.natDegree = n →
        f ∣ X ^ Nat.card K ^ n - X) ∧
      (X ^ Nat.card K ^ n - X : K[X]).Separable ∧
      ∀ f : K[X], Irreducible f → f.Separable := by
  obtain ⟨p, hchar⟩ := CharP.exists K
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨m, hprime, hm⟩ := FiniteField.card K p
  have hp : Fact p.Prime := ⟨hprime⟩
  have : NeZero n := ⟨by omega⟩
  refine ⟨?_, fun f _ hf hdeg =>
    (hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp (hdeg ▸ dvd_rfl), ?_,
    fun f hf => PerfectField.separable_of_irreducible hf⟩
  · obtain ⟨α, hα⟩ := Field.exists_primitive_element K (Extension K p n)
    have hint : IsIntegral K α := .of_finite K α
    refine ⟨minpoly K α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
      finrank_extension]
  · apply galois_poly_separable p
    rw [Nat.card_eq_fintype_card, hm, ← pow_mul]
    exact dvd_pow_self p (Nat.mul_ne_zero m.ne_zero (by omega))

end FiniteField
