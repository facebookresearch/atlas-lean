/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Order of the projective special linear group over a finite field

For `n ≥ 2` and a finite field `F` of order `q`, `|PSL_n(F)| = |SL_n(F)| / gcd(n, q - 1)`.

The center of `SL_n(F)` is isomorphic to the group of `n`-th roots of unity in `F`
(`Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity`). The unit group of `F` is cyclic of
order `q - 1`, so its `n`-th roots of unity are its `gcd(n, q - 1)`-th roots of unity, and there
are exactly `gcd(n, q - 1)` of them, the powers of a primitive root of that order. Lagrange's
theorem gives the order of the quotient.

## Main results

* `FiniteField.card_rootsOfUnity_eq_gcd`
* `Matrix.card_projectiveSpecialLinearGroup`

## References

* P. J. Cameron, *Notes on finite group theory*, October 2013, §2.3.2, p. 59,
  https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf.
* P. J. Cameron, *Classical Groups*, Chapter 2, §2.1, Theorem 2.3(b), p. 16.
-/

@[expose] public section

namespace FiniteField

/-- In a finite field `F` with `q` elements, the group of `n`-th roots of unity has
`gcd(n, q - 1)` elements, for every `n > 0`. -/
theorem card_rootsOfUnity_eq_gcd {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) :
    Nat.card (rootsOfUnity n F) = n.gcd (Fintype.card F - 1) := by
  classical
  set d := n.gcd (Fintype.card F - 1)
  have hcard : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hd : d ∣ Nat.card Fˣ := hcard ▸ Nat.gcd_dvd_right _ _
  have hdpos : d ≠ 0 := (Nat.gcd_pos_of_pos_left _ hn).ne'
  have : NeZero d := ⟨hdpos⟩
  have hroots : rootsOfUnity n F = rootsOfUnity d F := by
    rw [← rootsOfUnity_inf_rootsOfUnity]
    have htop : rootsOfUnity (Fintype.card F - 1) F = ⊤ := by
      ext x
      simp only [mem_rootsOfUnity, Subgroup.mem_top, iff_true]
      rw [← hcard]
      exact pow_card_eq_one'
    rw [htop, inf_top_eq]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hord : orderOf (g ^ (Nat.card Fˣ / d)) = d := by
    rw [← hg]
    exact orderOf_pow_orderOf_div (hg ▸ Nat.card_pos.ne') (hg ▸ hd)
  rw [hroots, (IsPrimitiveRoot.iff_orderOf.mpr hord).card_rootsOfUnity']

end FiniteField

namespace Matrix

/-- **Order of the projective special linear group over a finite field.** For `n ≥ 2` and a
finite field `F` of order `q`, `|PSL_n(F)| = |SL_n(F)| / gcd(n, q - 1)`.

Source: P. J. Cameron, *Notes on finite group theory*, October 2013, §2.3.2, p. 59, display
following the count of scalar matrices of determinant one,
https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf; P. J. Cameron, *Classical Groups*,
Chapter 2, §2.1, Theorem 2.3(b), p. 16. The proof is derived here. -/
theorem card_projectiveSpecialLinearGroup {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 2 ≤ n) :
    Nat.card (ProjectiveSpecialLinearGroup (Fin n) F) =
      Nat.card (SpecialLinearGroup (Fin n) F) / n.gcd (Fintype.card F - 1) := by
  have hcenter : Nat.card (Subgroup.center (SpecialLinearGroup (Fin n) F)) =
      n.gcd (Fintype.card F - 1) := by
    rw [Nat.card_congr (SpecialLinearGroup.center_equiv_rootsOfUnity).toEquiv, Fintype.card_fin,
      max_eq_left (by omega), FiniteField.card_rootsOfUnity_eq_gcd (by omega)]
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (SpecialLinearGroup (Fin n) F))
  rw [hcenter] at h
  rw [h, Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_left _ (by omega))]

end Matrix
