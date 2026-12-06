/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.RightDerivedQuotientInvariantsAction
public import MathlibExt.RepresentationTheory.GroupCohomology.RightDerivedInvariants
public import MathlibExt.RepresentationTheory.GroupCohomology.TrivialCoefficientsConjugation
public import MathlibExt.RepresentationTheory.FiniteIndexInjectives
public import Mathlib.Data.ZMod.Basic

/-!
# Right-derived subgroup invariants with their actual quotient action

Underlying quotient-subgroup invariants are the same actual subgroup-invariant
vectors. Exact scalar forgetting and restriction of injective models give the
ordinary derived comparison with subgroup cohomology. In characteristic two,
the constructed additive comparison is linear. For a commutative finite group
and trivial coefficients, both quotient actions have already been computed
from actual maps, so the coefficient comparison is equivariant.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
variable (N : Subgroup G) [N.Normal]

/-- This isomorphism keeps the actual invariant submodule and its coefficient maps. -/
def quotientInvariantsForgetIso :
    quotientToInvariantsFunctor (k := k) N ⋙ forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat k) ≅
      resFunctor (k := k) N.subtype ⋙ invariantsFunctor k N :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro M M' f
    simp only [Category.comp_id, Category.id_comp]
    rfl)

variable [HasInjectiveResolutions (Rep.{u} k G)] [HasInjectiveResolutions (Rep.{u} k N)]

/-- The underlying derived quotient-invariant object is computed by the actual restricted model. -/
def rightDerivedQuotientInvariantsUnderlyingIso (M : Rep.{u} k G) (n : ℕ) :
    (forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat k)).obj
        (((quotientToInvariantsFunctor (k := k) N).rightDerived n).obj M) ≅
      ((invariantsFunctor k N).rightDerived n).obj (res N.subtype M) :=
  ((Functor.rightDerivedCompIso (quotientToInvariantsFunctor (k := k) N)
      (forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat k)) n).app M).symm ≪≫
    (Functor.rightDerivedIsoOfNatIso (quotientInvariantsForgetIso (k := k) N) n).app M ≪≫
    Functor.rightDerivedCompIsoOfPreservesInjectiveObjects
      (resFunctor (k := k) N.subtype) (invariantsFunctor k N) M n

/-- The resolution used for subgroup cohomology is the actual restriction of the chosen G-model. -/
def restrictedInjectiveResolution (M : Rep.{u} k G) : InjectiveResolution (res N.subtype M) :=
  Functor.mapInjectiveResolution (resFunctor (k := k) N.subtype) (injectiveResolution M)

variable [HasExt.{u} (Rep.{u} k N)]

/-- No coefficient chart is an input: both maps come from the actual restricted resolution. -/
def rightDerivedQuotientInvariantsCohomologyAddEquiv (M : Rep.{u} k G) (n : ℕ) :
    ↥(((quotientToInvariantsFunctor (k := k) N).rightDerived n).obj M) ≃+
      groupCohomology (res N.subtype M) n :=
  ((rightDerivedQuotientInvariantsUnderlyingIso (k := k) N M n).
      toLinearEquiv.toAddEquiv).trans
    (groupCohomology.rightDerivedInvariantsAddEquiv (res N.subtype M)
      (restrictedInjectiveResolution (k := k) N M) n)

end Rep

namespace ModuleCat

/-- Additive equivalences of F2-modules are linear by the two actual scalar cases. -/
def zmodTwoLinearEquivOfAddEquiv {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) V] [Module (ZMod 2) W] (e : V ≃+ W) : V ≃ₗ[ZMod 2] W where
  __ := e
  map_smul' a x := by
    have h : a = 0 ∨ a = 1 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a
    rcases h with rfl | rfl <;> simp only [RingHom.id_apply, zero_smul, one_smul, map_zero]

end ModuleCat

namespace Rep

variable {G : Type} [CommGroup G] [Finite G] (N : Subgroup G) [N.Normal]
variable [HasInjectiveResolutions (Rep.{0} (ZMod 2) G)]
variable [HasInjectiveResolutions (Rep.{0} (ZMod 2) N)] [HasExt.{0} (Rep.{0} (ZMod 2) N)]

/-- The F2 coefficient comparison is linear and retains the native subgroup class. -/
def rightDerivedQuotientInvariantsH1LinearEquiv (M : Rep.{0} (ZMod 2) G) :
    ↥(((quotientToInvariantsFunctor (k := ZMod 2) N).rightDerived 1).obj M) ≃ₗ[ZMod 2]
      groupCohomology (res N.subtype M) 1 :=
  ModuleCat.zmodTwoLinearEquivOfAddEquiv
    (rightDerivedQuotientInvariantsCohomologyAddEquiv (k := ZMod 2) N M 1)

/-- The actual quotient actions are proved trivial before using the computed coefficient comparison. -/
def rightDerivedQuotientInvariantsH1RepIso (M : Rep.{0} (ZMod 2) G) [M.IsTrivial] :
    ((quotientToInvariantsFunctor (k := ZMod 2) N).rightDerived 1).obj M ≅
      groupCohomology.quotientSubgroupH1 M N :=
  Rep.mkIso (.mk (rightDerivedQuotientInvariantsH1LinearEquiv N M) (fun q => by
    apply LinearMap.ext
    intro x
    simp only [Representation.isTrivial_apply]))

/-- The representation isomorphism has exactly the previously computed coefficient map. -/
@[simp]
lemma rightDerivedQuotientInvariantsH1RepIso_hom_apply
    (M : Rep.{0} (ZMod 2) G) [M.IsTrivial]
    (x : ↥(((quotientToInvariantsFunctor (k := ZMod 2) N).rightDerived 1).obj M)) :
    (rightDerivedQuotientInvariantsH1RepIso N M).hom.hom x =
      rightDerivedQuotientInvariantsCohomologyAddEquiv (k := ZMod 2) N M 1 x := rfl

end Rep
