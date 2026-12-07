/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestrictionDegreeZero

@[expose] public section

open CategoryTheory groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

#check @groupCohomology.cor_zero_apply

-- For `H = ⊤` the norm is the identity: one coset, represented by an element of `H`.
example (A : Rep.{u} k G) [DecidableRel (QuotientGroup.rightRel (⊤ : Subgroup G))]
    (x : (Rep.res (⊤ : Subgroup G).subtype A).ρ.invariants) :
    ((H0Iso A).hom (cor ⊤ A 0 ((H0Iso (Rep.res (⊤ : Subgroup G).subtype A)).inv x)) : A) =
      (x : A) := by
  rw [cor_zero_apply, Fintype.sum_eq_single (QuotientGroup.mk 1 : G ⧸ (⊤ : Subgroup G))
    fun q hq => (hq (by
      induction q using QuotientGroup.induction_on with
      | H g => exact QuotientGroup.eq.mpr (Subgroup.mem_top _))).elim]
  exact x.2 ⟨_, Subgroup.mem_top _⟩

-- For the trivial subgroup of a finite group, corestriction in degree `0` is `a ↦ ∑_g g a`.
example [Fintype G] (A : Rep.{u} k G) [DecidableRel (QuotientGroup.rightRel (⊥ : Subgroup G))]
    (x : (Rep.res (⊥ : Subgroup G).subtype A).ρ.invariants) :
    ((H0Iso A).hom (cor ⊥ A 0 ((H0Iso (Rep.res (⊥ : Subgroup G).subtype A)).inv x)) : A) =
      ∑ q : G ⧸ (⊥ : Subgroup G), A.ρ q.out (x : A) :=
  cor_zero_apply ⊥ A x
