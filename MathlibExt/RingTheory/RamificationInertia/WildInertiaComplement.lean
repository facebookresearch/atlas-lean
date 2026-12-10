/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotients
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Solvable

/-!
# A cyclic complement of the wild inertia group

Let `B` be a discrete valuation ring whose residue field has prime characteristic `p`, let a
finite group `G` act faithfully on `B` by ring automorphisms, and let
`G_i = Ideal.ramificationGroup G 𝔪_B i` be the lower ramification groups. Suppose that a
uniformizer `ϖ` generates `B` as an algebra over a ring `A` on which the inertia group `G_0` acts
trivially (the hypothesis of `Ideal.isPGroup_ramificationGroup_one`).

Then the wild inertia group `G_1` is a normal `p`-subgroup of `G_0` whose index is prime to `p`,
so by the existence part of the Schur–Zassenhaus theorem (Mathlib's
`Subgroup.exists_right_complement'_of_coprime`) it has a complement `C` in `G_0`. The complement
maps isomorphically onto `G_0 / G_1`, so it is cyclic of order prime to `p`, and `G_0` is the
semidirect product of `G_1` and `C`. As an extension of the cyclic group `G_0 / G_1` by the
nilpotent group `G_1`, the inertia group `G_0` is solvable. This is the version for a finite group
acting faithfully on a discrete valuation ring, under the hypothesis on `ϖ` above, of
Fontaine–Ouyang, *Theory of p-adic Galois Representations*, §1.3.1, p. 23, Proposition 1.64 (3)
and Remark 1.65 (b), first assertion, which are stated for the Galois group of a finite Galois
extension `L` of a local field `K`.

## Main results

* `Ideal.exists_isComplement'_ramificationGroup_one`: `G_1` has a cyclic complement in `G_0` of
  order prime to `p`.
* `Ideal.isSolvable_ramificationGroup_zero`: `G_0` is solvable.

Not covered: the solvability of `G` itself when the residue field is finite (Remark 1.65 (b),
second assertion), and the conjugacy of the complements.
-/

@[expose] public section

open IsLocalRing

namespace Ideal

variable {B : Type*} [CommRing B] {G : Type*} [Group G] [MulSemiringAction G B]
  [IsDomain B] [IsDiscreteValuationRing B] {ϖ : B}

/-- `G_1`, as a subgroup of `G_0`, is a `p`-group: `Ideal.isPGroup_ramificationGroup_one`
pulled back along the inclusion `G_0 → G`. -/
private theorem isPGroup_ramificationGroup_one_subgroupOf [Finite G] [FaithfulSMul G B]
    (hϖ : Irreducible ϖ) {A : Type*} [CommRing A] [Algebra A B]
    [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ) [CharP (ResidueField B) p] :
    IsPGroup p ((ramificationGroup G (maximalIdeal B) 1).subgroupOf
      (ramificationGroup G (maximalIdeal B) 0)) :=
  (isPGroup_ramificationGroup_one hϖ hgen p).comap_of_injective _
    (Subgroup.subtype_injective _)

/-- The order of `G_1` is prime to its index in `G_0`: it is a power of `p`, and the index,
the order of `G_0 / G_1`, is prime to `p`. -/
private theorem coprime_card_index_ramificationGroup_one_subgroupOf [Finite G]
    [FaithfulSMul G B] (hϖ : Irreducible ϖ) {A : Type*} [CommRing A] [Algebra A B]
    [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p] :
    (Nat.card ((ramificationGroup G (maximalIdeal B) 1).subgroupOf
      (ramificationGroup G (maximalIdeal B) 0))).Coprime
      ((ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (ramificationGroup G (maximalIdeal B) 0)).index := by
  obtain ⟨k, hk⟩ :=
    IsPGroup.iff_card.mp (isPGroup_ramificationGroup_one_subgroupOf (G := G) hϖ hgen p)
  rw [hk, Subgroup.index_eq_card]
  exact Nat.Coprime.pow_left k
    (coprime_card_ramificationQuotientZero (G := G) hϖ hgen p).symm

/-- **The wild inertia group has a cyclic complement in the inertia group** (Fontaine–Ouyang,
Proposition 1.64 (3): `G_0` is the semidirect product of a cyclic group of order prime to `p`
with the normal subgroup `G_1`, whose order is a power of `p`). For a finite group `G` acting
faithfully on a discrete valuation ring `B` whose residue field has prime characteristic `p`,
with a uniformizer `ϖ` generating `B` over a ring `A` on which `G_0` acts trivially, there is a
subgroup `C` of `G_0` that is a complement of `G_1` in `G_0` (`G_1 ∩ C = 1` and `G_1 C = G_0`),
cyclic and of order prime to `p`. -/
theorem exists_isComplement'_ramificationGroup_one [Finite G] [FaithfulSMul G B]
    (hϖ : Irreducible ϖ) {A : Type*} [CommRing A] [Algebra A B]
    [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p] :
    ∃ C : Subgroup (ramificationGroup G (maximalIdeal B) 0),
      ((ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (ramificationGroup G (maximalIdeal B) 0)).IsComplement' C ∧
      IsCyclic C ∧ (Nat.card C).Coprime p := by
  obtain ⟨C, hC⟩ := Subgroup.exists_right_complement'_of_coprime
    (coprime_card_index_ramificationGroup_one_subgroupOf (G := G) hϖ hgen p)
  refine ⟨C, hC, ?_, ?_⟩
  · have := isCyclic_ramificationQuotientZero (G := G) hϖ hgen
    exact isCyclic_of_surjective hC.symm.QuotientMulEquiv.toMonoidHom
      hC.symm.QuotientMulEquiv.surjective
  · rw [← Nat.card_congr hC.symm.QuotientMulEquiv.toEquiv]
    exact coprime_card_ramificationQuotientZero hϖ hgen p

/-- **The inertia group is solvable** (Fontaine–Ouyang, Remark 1.65 (b), first assertion), under
the hypotheses of `Ideal.exists_isComplement'_ramificationGroup_one`: `G_0` is an extension of
the cyclic group `G_0 / G_1` by the `p`-group `G_1`, which is nilpotent. -/
theorem isSolvable_ramificationGroup_zero [Finite G] [FaithfulSMul G B]
    (hϖ : Irreducible ϖ) {A : Type*} [CommRing A] [Algebra A B]
    [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p] :
    Group.IsSolvable (ramificationGroup G (maximalIdeal B) 0) := by
  have : Group.IsNilpotent ((ramificationGroup G (maximalIdeal B) 1).subgroupOf
      (ramificationGroup G (maximalIdeal B) 0)) :=
    (isPGroup_ramificationGroup_one_subgroupOf (G := G) hϖ hgen p).isNilpotent
  have := isCyclic_ramificationQuotientZero (G := G) hϖ hgen
  have : Group.IsSolvable (ramificationGroup G (maximalIdeal B) 0 ⧸
      (ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (ramificationGroup G (maximalIdeal B) 0)) :=
    Group.isSolvable_of_comm IsCyclic.commGroup.mul_comm
  exact Group.isSolvable_of_subgroup_quotient
    ((ramificationGroup G (maximalIdeal B) 1).subgroupOf (ramificationGroup G (maximalIdeal B) 0))

end Ideal
