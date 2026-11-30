/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RamificationInertia.DifferentRamification

/-!
# Tests for the different through a generator

For a finite group acting faithfully on a nontrivial commutative ring `B` and fixing the image of
`A`, the orbit polynomial of an `A`-algebra generator has degree `|G|`. In Mathlib's setting of
`differentIdeal`, for a Galois group `G` of `B` over `A` and a generator `x` of `B` over `A` whose
image generates `L` over `K`, `∏_{s ≠ 1} (x - s • x)` lies in the different.
-/

open IsLocalRing IsDiscreteValuationRing Polynomial

/-- The orbit polynomial of a generator under a faithful action has degree `|G|`. -/
example {A B G : Type*} [CommRing A] [CommRing B] [Nontrivial B] [Algebra A B] [Group G]
    [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B] [FaithfulSMul G B] {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) :
    (prodXSubSMul G B x).natDegree = Fintype.card G := by
  rw [MulSemiringAction.prodXSubSMul_eq_prod_X_sub_C_smul hx,
    natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C _]
  simp

/-- In Mathlib's setting of `differentIdeal`, the generator of the different lies in it. -/
example {A K L B : Type*} [CommRing A] [Field K] [CommRing B] [Field L] [Algebra A K]
    [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsScalarTower A B L] [IsDomain A] [IsFractionRing A K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure B A L] [IsIntegrallyClosed A]
    [IsDedekindDomain B] [Module.IsTorsionFree A B] {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [MulSemiringAction G B] [IsGaloisGroup G A B] {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) (hxL : Algebra.adjoin K {algebraMap B L x} = ⊤) :
    ∏ s ∈ Finset.univ.erase (1 : G), (x - s • x) ∈ differentIdeal A B := by
  rw [differentIdeal_eq_span_prod_sub_smul (G := G) (K := K) (L := L) hx hxL]
  exact Ideal.subset_span rfl
