/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RamificationInertia.UpperRamificationGroupsBaseChange

/-!
# Tests for upper ramification groups through a common generator

Along the identity the Herbrand function and the upper ramification groups are unchanged, and
through a common generator an element of `G'` lies in `G'^v` exactly when its image lies in `G^v`.
-/

open IsLocalRing IsDiscreteValuationRing

/-- Along the identity, the Herbrand function is unchanged. -/
example {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B] (P : Ideal B) :
    Ideal.herbrandFunction G P = Ideal.herbrandFunction G P :=
  Ideal.herbrandFunction_eq_of_ramificationGroup_eq_comap P P (MonoidHom.id G)
    Function.surjective_id fun _ => (Subgroup.comap_id _).symm

/-- Along the identity, each upper ramification group is its own preimage. -/
example {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B] (P : Ideal B)
    (v : ℝ) :
    Ideal.upperRamificationGroup G P v =
      (Ideal.upperRamificationGroup G P v).comap (MonoidHom.id G) :=
  Ideal.upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap P P (MonoidHom.id G)
    Function.surjective_id (fun _ => (Subgroup.comap_id _).symm) v

/-- Through a common generator, `τ ∈ G^v` exactly when `ρ⁻¹ τ ∈ G'^v`. -/
example {A A' B B' G G' : Type*} [CommRing A] [CommRing A'] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [CommRing B'] [IsDomain B'] [IsDiscreteValuationRing B']
    [Algebra A B] [Algebra A' B'] [Algebra B B'] [Group G] [Group G'] [Finite G] [Finite G']
    [MulSemiringAction G B] [MulSemiringAction G' B'] [SMulCommClass G A B]
    [SMulCommClass G' A' B'] (ρ : G' ≃* G)
    (hρ : ∀ (σ : G') (b : B), σ • algebraMap B B' b = algebraMap B B' (ρ σ • b))
    (hv : ∀ b : B, addVal B' (algebraMap B B' b) = addVal B b) {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) (hx' : Algebra.adjoin A' {algebraMap B B' x} = ⊤) (v : ℝ)
    (τ : G) :
    τ ∈ Ideal.upperRamificationGroup G (maximalIdeal B) v ↔
      ρ.symm τ ∈ Ideal.upperRamificationGroup G' (maximalIdeal B') v := by
  rw [← (upperRamificationGroup_properties_of_algebraMap ρ hρ hv hx hx').2 v,
    Subgroup.mem_map_equiv]
