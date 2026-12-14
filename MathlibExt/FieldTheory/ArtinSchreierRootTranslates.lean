/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-!
# The translates of an Artin–Schreier root

Let `K` have prime characteristic `p`, `a ∈ K`, and let `α` be a root of `X ^ p - X - a` in an
extension field `L` of `K`. Then the roots of `X ^ p - X - a` in `L` are exactly the `α + c` with
`c` in the prime subfield `𝔽_p` of `L`, which has `p` elements, and `K(α)` is a splitting field of
`X ^ p - X - a` over `K`.

For `β ∈ L`, `β ^ p - β - a = (β - α) ^ p - (β - α)`, and the roots of `X ^ p - X` form the prime
subfield (`Subfield.mem_bot_iff_pow_eq_self`). Over `L` the polynomial is `X ^ p - X` composed
with `X - α`, so it splits, and all its roots lie in `K(α)`.

## Main results

* `Polynomial.artinSchreier_roots_and_isSplittingField`

## References

* K. Conrad, *Linear Independence of Characters*, Theorem 5.13, pp. 14–15,
  https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf.
-/

@[expose] public section

open IntermediateField

namespace Polynomial

/-- **The translates of an Artin–Schreier root.** Let `K` be a field of prime characteristic `p`,
`a ∈ K`, and `α` a root of `X ^ p - X - a` in a field extension `L` of `K`. Then `β ∈ L` is a root
of `X ^ p - X - a` exactly when `β = α + c` for some `c` in the prime subfield of `L`; the prime
subfield has `p` elements, so these `p` roots are distinct; and `K(α)` is a splitting field of
`X ^ p - X - a` over `K`. (The source assumes that `X ^ p - X - a` has no root in `K`; the
statement holds without that assumption.)

Source: K. Conrad, *Linear Independence of Characters*, Theorem 5.13, the direction starting with
a polynomial having no root in the base field, pp. 14–15,
https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf; the proof is derived here. -/
theorem artinSchreier_roots_and_isSplittingField {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [CharP K p] (a : K) {α : L}
    (hα : α ^ p - α - algebraMap K L a = 0) :
    (∀ β : L, β ^ p - β - algebraMap K L a = 0 ↔ ∃ c ∈ (⊥ : Subfield L), β = α + c) ∧
      Nat.card (⊥ : Subfield L) = p ∧
      IsSplittingField K K⟮α⟯ (X ^ p - X - C a) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hkey : ∀ β : L, β ^ p - β - algebraMap K L a = (β - α) ^ p - (β - α) := by
    intro β
    rw [sub_pow_char]
    linear_combination hα
  have hroots : ∀ β : L, β ^ p - β - algebraMap K L a = 0 ↔
      ∃ c ∈ (⊥ : Subfield L), β = α + c := by
    intro β
    rw [hkey, sub_eq_zero, ← Subfield.mem_bot_iff_pow_eq_self (F := L) (p := p)]
    exact ⟨fun h => ⟨β - α, h, by ring⟩, fun ⟨c, hc, h⟩ => by rw [h]; simpa using hc⟩
  refine ⟨hroots, Subfield.card_bot L p, ?_⟩
  have hP : (X ^ p - X - C a : K[X]) ≠ 0 := by
    rw [sub_sub]
    refine (monic_X_pow_sub ?_).ne_zero
    rw [degree_X_add_C]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hmap : (X ^ p - X - C a : K[X]).map (algebraMap K L) =
      (X ^ p - X : L[X]).comp (X - C α) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, sub_comp, pow_comp, X_comp]
    rw [sub_pow_char, ← C_pow]
    have ha : algebraMap K L a = α ^ p - α := by linear_combination -hα
    rw [ha, C_sub]
    ring
  have hsplit : ((X ^ p - X - C a : K[X]).map (algebraMap K L)).Splits := by
    rw [hmap]
    exact (splits_X_pow_char_sub_X L p).comp_X_sub_C α
  have hmem : ∀ x ∈ (X ^ p - X - C a : K[X]).rootSet L, x ∈ K⟮α⟯ := by
    intro x hx
    rw [mem_rootSet_of_ne hP] at hx
    simp only [map_sub, map_pow, aeval_X, aeval_C] at hx
    obtain ⟨c, hc, rfl⟩ := (hroots x).mp hx
    exact add_mem (mem_adjoin_simple_self K α)
      ((bot_le : (⊥ : Subfield L) ≤ (K⟮α⟯).toSubfield) hc)
  rw [IntermediateField.isSplittingField_iff]
  refine ⟨splits_of_splits hsplit hmem, le_antisymm ?_ ?_⟩
  · rw [adjoin_simple_le_iff]
    refine subset_adjoin K _ ?_
    rw [mem_rootSet_of_ne hP]
    simpa using hα
  · rw [adjoin_le_iff]
    exact hmem

end Polynomial
