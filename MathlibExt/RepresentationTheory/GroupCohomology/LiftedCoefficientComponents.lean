/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.LiftedRankOneCokernel
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Native invariant and cohomology coefficients in lifted rank-one coordinates

The maps are the actual invariant restriction of a representation morphism
and the native maps on cohomology. The degree-one and degree-two statements
start with native cocycles and use the corresponding native quotient
projection squares. No derived comparison is part of these component laws.
-/

@[expose] public noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace Rep

variable {R : Type u} [CommRing R] {G : Type w} [Group G]

/-- Native postcomposition retains the invariant-vector value in independent worlds. -/
lemma liftedRankOneInvariantCoefficient_apply {M N : Rep.{v} R G} (f : M ⟶ N)
    (h : (ModuleCat.liftedRankOneHomFunctor R).obj ((invariantsFunctor R G).obj M))
    (a : ULift.{v} R) :
    ((((ModuleCat.liftedRankOneHomFunctor R).map
      ((invariantsFunctor R G).map f)).hom h).hom a).down.val =
        f.hom ((h.hom a).down.val) := by
  change (((invariantsFunctor R G).map f).hom ((h.hom a).down)).val =
    f.hom ((h.hom a).down.val)
  rfl

end Rep

namespace groupCohomology

variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable {A : Rep.{v} k H} {B : Rep.{v} k G} (f : G →* H) (φ : Rep.res f A ⟶ B)

/-- A native H1 class maps to the native image cocycle class in the unit coordinate. -/
lemma liftedRankOne_H1π_coefficient_unit (z : cocycles₁ A) :
    ((((ModuleCat.liftedRankOneHomFunctor k).map (map f φ 1)).hom
      ((ModuleCat.liftedRankOneHomLinearEquiv k (groupCohomology A 1)).symm
        (ULift.up ((H1π A).hom z)))).hom (ULift.up (1 : k))).down =
          (H1π B).hom ((mapCocycles₁ f φ).hom z) := by
  have hp : (map f φ 1).hom ((H1π A).hom z) =
      (H1π B).hom ((mapCocycles₁ f φ).hom z) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg
        (fun m : ModuleCat.of k (cocycles₁ A) ⟶ groupCohomology B 1 => m.hom z)
        (H1π_comp_map f φ)
  simpa only [ModuleCat.liftedRankOneHomFunctor_map_apply,
    ModuleCat.liftedRankOneHomLinearEquiv_symm_apply, one_smul] using hp

/-- A native H2 carry class uses the same actual cocycle quotient square. -/
lemma liftedRankOne_H2π_coefficient_unit (z : cocycles₂ A) :
    ((((ModuleCat.liftedRankOneHomFunctor k).map (map f φ 2)).hom
      ((ModuleCat.liftedRankOneHomLinearEquiv k (groupCohomology A 2)).symm
        (ULift.up ((H2π A).hom z)))).hom (ULift.up (1 : k))).down =
          (H2π B).hom ((mapCocycles₂ f φ).hom z) := by
  have hp : (map f φ 2).hom ((H2π A).hom z) =
      (H2π B).hom ((mapCocycles₂ f φ).hom z) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg
        (fun m : ModuleCat.of k (cocycles₂ A) ⟶ groupCohomology B 2 => m.hom z)
        (H2π_comp_map f φ)
  simpa only [ModuleCat.liftedRankOneHomFunctor_map_apply,
    ModuleCat.liftedRankOneHomLinearEquiv_symm_apply, one_smul] using hp

end groupCohomology
