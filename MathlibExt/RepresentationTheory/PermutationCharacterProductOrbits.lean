/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.CharacterIrreducibleCriterion
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Basic.Complex.Basic

/-!
# Pairing two permutation characters counts product orbits

Let a finite group `G` act on finite sets `X` and `Y`, with permutation characters
`π_X(g) = |X^g|` and `π_Y(g) = |Y^g|` (numbers of fixed points, as complex numbers). The number of
orbits of `G` on `X × Y` is the class inner product `⟨π_X, π_Y⟩_G`
(`CharacterTheory.classInnerProduct`).

The fixed points of `g` on `X × Y` are the pairs of fixed points, and `g⁻¹` has the same fixed
points as `g`, so `⟨π_X, π_Y⟩_G = |G|⁻¹ ∑_g |(X × Y)^g|`, which is the number of orbits by
Burnside's lemma (`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`).

## Main results

* `CharacterTheory.card_orbits_prod_eq_classInnerProduct`

## References

* D. Chua, *Part II — Representation Theory*, Lent 2016, notes based on lectures by S. Martin, §7,
  lemma on the action on two sets, p. 33,
  https://dec41.user.srcf.net/notes/II_L/representation_theory.pdf.
* P. J. Cameron, *Notes on permutation characters*, May 2001, p. 1,
  https://webspace.maths.qmul.ac.uk/p.j.cameron/permgps/pc.pdf.
-/

@[expose] public section

open MulAction

namespace CharacterTheory

/-- **Pairing two permutation characters counts product orbits.** Let a finite group `G` act on
finite sets `X` and `Y`, with complex permutation characters `π_X(g) = |X^g|` and
`π_Y(g) = |Y^g|` (numbers of fixed points). The number of orbits of `G` on `X × Y`, for the
action on both coordinates, is the class inner product `⟨π_X, π_Y⟩_G`.

Source: D. Chua, *Part II — Representation Theory*, Lent 2016, notes based on lectures by
S. Martin, §7, lemma on the action on two sets and its proof, p. 33,
https://dec41.user.srcf.net/notes/II_L/representation_theory.pdf; the proof is derived here from
Burnside's lemma. -/
theorem card_orbits_prod_eq_classInnerProduct {G : Type} [Group G] [Fintype G]
    (X Y : Type*) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y] :
    letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp)
    (Nat.card (orbitRel.Quotient G (X × Y)) : ℂ) =
      classInnerProduct (k := ℂ) (fun g : G => (Nat.card (fixedBy X g) : ℂ))
        (fun g : G => (Nat.card (fixedBy Y g) : ℂ)) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  simp only [classInnerProduct]
  have hfix : ∀ g : G, Nat.card (fixedBy (X × Y) g) =
      Nat.card (fixedBy X g) * Nat.card (fixedBy Y g⁻¹) := by
    intro g
    rw [fixedBy_inv, ← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun p => ⟨⟨p.1.1, (Prod.ext_iff.mp p.2).1⟩, ⟨p.1.2, (Prod.ext_iff.mp p.2).2⟩⟩
        invFun := fun q => ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩
        left_inv := fun p => rfl
        right_inv := fun q => rfl }
  have hB := sum_card_fixedBy_eq_card_orbits_mul_card_group G (X × Y)
  simp only [Fintype.card_eq_nat_card] at hB
  have hB' : (∑ g : G, (Nat.card (fixedBy X g) : ℂ) * (Nat.card (fixedBy Y g⁻¹) : ℂ)) =
      (Nat.card (orbitRel.Quotient G (X × Y)) : ℂ) * (Nat.card G : ℂ) := by
    simp_rw [← Nat.cast_mul, ← hfix]
    rw [← Nat.cast_sum, hB, Nat.cast_mul]
  rw [hB']
  have hG : (Nat.card G : ℂ) ≠ 0 := by simp
  field_simp

end CharacterTheory
