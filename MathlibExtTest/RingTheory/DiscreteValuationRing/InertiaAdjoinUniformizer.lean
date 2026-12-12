/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.InertiaAdjoinUniformizer
public import MathlibExt.RingTheory.RamificationInertia.WildInertiaComplement
public import Mathlib.RingTheory.IsGaloisGroup.Defs
/-!
# Tests for the generator hypothesis from the inertia group

Exercises for `MathlibExt.RingTheory.DiscreteValuationRing.InertiaAdjoinUniformizer`: a
uniformizer generates `B` over the invariant ring of a group that is its own inertia group, and
the generator hypothesis of the ramification API follows for the inertia group `G_0`.
-/

open IsLocalRing

variable {A₀ B : Type*} [CommRing A₀] [IsDomain A₀] [IsDiscreteValuationRing A₀] [CommRing B]
  [IsDomain B] [IsDiscreteValuationRing B] [Algebra A₀ B] [IsLocalHom (algebraMap A₀ B)]
  [Module.Finite A₀ B] [FaithfulSMul A₀ B]
  [Algebra.IsSeparable (ResidueField A₀) (ResidueField B)]

-- A Galois group that is its own inertia group: the residue extension is trivial and a
-- uniformizer generates.
example (G₀ : Type*) [Group G₀] [Finite G₀] [MulSemiringAction G₀ B] [IsGaloisGroup G₀ A₀ B]
    (hI : Ideal.inertia G₀ (maximalIdeal B) = ⊤) {ϖ : B} (hϖ : Irreducible ϖ) :
    Module.finrank (ResidueField A₀) (ResidueField B) = 1 ∧ Algebra.adjoin A₀ {ϖ} = ⊤ :=
  ⟨IsLocalRing.finrank_residueField_eq_one_of_inertia_eq_top G₀ hI,
    IsDiscreteValuationRing.adjoin_uniformizer_eq_top_of_inertia_eq_top G₀ hI hϖ⟩

-- The derived generator hypothesis feeds the ramification API: here, `G_0` is solvable.
example {G : Type*} [Group G] [Finite G] [MulSemiringAction G B] [FaithfulSMul G B]
    [SMulCommClass (Ideal.ramificationGroup G (maximalIdeal B) 0) A₀ B]
    [Algebra.IsInvariant A₀ B (Ideal.ramificationGroup G (maximalIdeal B) 0)]
    {ϖ : B} (hϖ : Irreducible ϖ) (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p] :
    Group.IsSolvable (Ideal.ramificationGroup G (maximalIdeal B) 0) :=
  Ideal.isSolvable_ramificationGroup_zero hϖ
    (Ideal.adjoin_uniformizer_eq_top_of_isInvariant_ramificationGroup_zero (A₀ := A₀) G hϖ) p
