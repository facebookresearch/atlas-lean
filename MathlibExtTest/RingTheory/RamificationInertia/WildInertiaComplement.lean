/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.WildInertiaComplement

/-!
# Tests for the cyclic complement of the wild inertia group

Exercises for `MathlibExt.RingTheory.RamificationInertia.WildInertiaComplement`: the complement
of `G_1` in `G_0`, its cyclicity and order prime to `p`, and the solvability of `G_0`.
-/

open IsLocalRing

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  {G : Type*} [Group G] [MulSemiringAction G B] {ϖ : B}
  {A : Type*} [CommRing A] [Algebra A B]
  [SMulCommClass (Ideal.ramificationGroup G (maximalIdeal B) 0) A B]

-- The complement meets `G_1` trivially, and its order is the index of `G_1` in `G_0`.
example [Finite G] [FaithfulSMul G B] (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤)
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p] :
    ∃ C : Subgroup (Ideal.ramificationGroup G (maximalIdeal B) 0),
      Disjoint ((Ideal.ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (Ideal.ramificationGroup G (maximalIdeal B) 0)) C ∧
      Nat.card C = ((Ideal.ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (Ideal.ramificationGroup G (maximalIdeal B) 0)).index ∧ IsCyclic C := by
  obtain ⟨C, hC, hcyc, -⟩ :=
    Ideal.exists_isComplement'_ramificationGroup_one (G := G) hϖ hgen p
  exact ⟨C, hC.disjoint, hC.symm.index_eq_card.symm, hcyc⟩

-- The order of the complement is not divisible by `p`.
example [Finite G] [FaithfulSMul G B] (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤)
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p] :
    ∃ C : Subgroup (Ideal.ramificationGroup G (maximalIdeal B) 0),
      ((Ideal.ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (Ideal.ramificationGroup G (maximalIdeal B) 0)).IsComplement' C ∧ ¬ p ∣ Nat.card C := by
  obtain ⟨C, hC, -, hcop⟩ :=
    Ideal.exists_isComplement'_ramificationGroup_one (G := G) hϖ hgen p
  exact ⟨C, hC, (Nat.Prime.coprime_iff_not_dvd Fact.out).mp hcop.symm⟩

-- `G_0` is solvable.
example [Finite G] [FaithfulSMul G B] (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤)
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p] :
    Group.IsSolvable (Ideal.ramificationGroup G (maximalIdeal B) 0) :=
  Ideal.isSolvable_ramificationGroup_zero hϖ hgen p
