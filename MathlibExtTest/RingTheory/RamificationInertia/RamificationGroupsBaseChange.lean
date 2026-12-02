/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RamificationInertia.RamificationGroupsBaseChange

/-!
# Tests for ramification groups through a common generator

The identity map of a discrete valuation ring identifies each ramification group with itself, a
surjective compatible homomorphism carries the ramification groups of `B'` onto those of `B`, and
`i_{G'}(1) = ∞` through the comparison.
-/

open IsLocalRing IsDiscreteValuationRing

/-- Along the identity, the comparison is trivial. -/
example {A B G : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] [Group G] [MulSemiringAction G B] [SMulCommClass G A B] {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) (i : ℤ) :
    Ideal.ramificationGroup G (maximalIdeal B) i =
      (Ideal.ramificationGroup G (maximalIdeal B) i).comap (MonoidHom.id G) :=
  ramificationGroup_eq_comap_of_algebraMap (B := B) (B' := B) (A := A) (A' := A)
    (MonoidHom.id G) (fun _ _ => rfl) (fun _ => rfl) hx hx i

/-- A surjective compatible homomorphism carries `G'_i` onto `G_i`: every `τ ∈ G_i` is `ρ σ` for
some `σ ∈ G'_i`. -/
example {A A' B B' G G' : Type*} [CommRing A] [CommRing A'] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [CommRing B'] [IsDomain B'] [IsDiscreteValuationRing B']
    [Algebra A B] [Algebra A' B'] [Algebra B B'] [Group G] [Group G'] [MulSemiringAction G B]
    [MulSemiringAction G' B'] [SMulCommClass G A B] [SMulCommClass G' A' B'] (ρ : G' →* G)
    (hρs : Function.Surjective ρ)
    (hρ : ∀ (σ : G') (b : B), σ • algebraMap B B' b = algebraMap B B' (ρ σ • b))
    (hv : ∀ b : B, addVal B' (algebraMap B B' b) = addVal B b) {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) (hx' : Algebra.adjoin A' {algebraMap B B' x} = ⊤) (i : ℤ)
    {τ : G} (hτ : τ ∈ Ideal.ramificationGroup G (maximalIdeal B) i) :
    ∃ σ ∈ Ideal.ramificationGroup G' (maximalIdeal B') i, ρ σ = τ := by
  rw [← map_ramificationGroup_eq_of_algebraMap ρ hρs hρ hv hx hx' i] at hτ
  exact hτ

/-- The function `i_G` of the image of the generator. -/
example {B B' G G' : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing B']
    [IsDomain B'] [IsDiscreteValuationRing B'] [Algebra B B'] [Group G] [Group G']
    [MulSemiringAction G B] [MulSemiringAction G' B'] (ρ : G' →* G)
    (hρ : ∀ (σ : G') (b : B), σ • algebraMap B B' b = algebraMap B B' (ρ σ • b))
    (hv : ∀ b : B, addVal B' (algebraMap B B' b) = addVal B b) (x : B) :
    iG (algebraMap B B' x) (1 : G') = ⊤ := by
  rw [iG_algebraMap ρ hρ hv, map_one, iG_def, one_smul, sub_self, (addVal B).map_zero]
