/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.Functors
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.Isomorphism
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ResolutionComparison
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.CompositionNaturality

/-!
# Genuine ordinary Tor names for the actual functor pair

Exact scalar restriction commutes with ordinary left derivation. Hence the outer
R-valued coefficient functor computes restricted Tor over S. The actual balanced ordinary
composite is naturally tensor over R, so its left derivation computes the ordinary Tor
abutment. These isomorphisms are earned from existing exact-postcomposition and natural
isomorphism derivation APIs; they are not spectral E₂ or convergence inputs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The R-valued outer derived coefficient functor is the actual restricted S-Tor functor. -/
def outerTorRestrictionIso (f : R →+* S) (N : ModuleCat.{u} S) (p : ℕ) :
    outerCoefficientTor f N p ≅
      ((curriedTensor (ModuleCat.{u} S)).obj N).leftDerived p ⋙ ModuleCat.restrictScalars f := by
  letI := BaseChange.restrictModules_preservesHomology.{u, u, 0} f
  exact (((curriedTensor (ModuleCat.{u} S)).obj N).
    leftDerivedCompIsoOfPreservesHomology (ModuleCat.restrictScalars f) p).symm

/-- Tensoring by the actual regular S module and restricting is exactly restriction. -/
def coefficientUnitIso (f : R →+* S) :
    coefficientTensor f (𝟙_ (ModuleCat.{u} S)) ≅ ModuleCat.restrictScalars f :=
  isoWhiskerRight (leftUnitorNatIso (ModuleCat.{u} S)) (ModuleCat.restrictScalars f) ≪≫
    Functor.leftUnitor (ModuleCat.restrictScalars f)

/-- The ordinary derived composite is ordinary Tor over R with the actual restricted N.
This gives the abutment name by deriving an earned balanced tensor isomorphism. -/
def compositeOrdinaryTorIso (f : R →+* S) (N : ModuleCat.{u} S) (n : ℕ) :
    (letI := scalarExtension_additive f
      (scalarExtension f ⋙ coefficientTensor f N).leftDerived n) ≅
      ((curriedTensor (ModuleCat.{u} R)).obj
        ((ModuleCat.restrictScalars f).obj N)).leftDerived n := by
  letI := scalarExtension_additive f
  exact NatIso.leftDerived (ordinaryCompositeIso f N) n

/-- Exact-postcomposition comparison respects every actual outer coefficient-module map. -/
theorem outerTorRestrictionIso_naturality_coefficient
    (f : R →+* S) {N N' : ModuleCat.{u} S} (g : N ⟶ N') (p : ℕ) :
    (let α := (curriedTensor (ModuleCat.{u} S)).map g
      NatTrans.leftDerived (whiskerRight α (ModuleCat.restrictScalars f)) p ≫
          (outerTorRestrictionIso f N' p).hom =
        (outerTorRestrictionIso f N p).hom ≫
          whiskerRight (NatTrans.leftDerived α p) (ModuleCat.restrictScalars f)) := by
  letI := BaseChange.restrictModules_preservesHomology.{u, u, 0} f
  let α := (curriedTensor (ModuleCat.{u} S)).map g
  have h := Functor.leftDerivedCompIsoOfPreservesHomology_hom_naturality_functor
    α (ModuleCat.restrictScalars f) p
  apply (cancel_epi
    (((curriedTensor (ModuleCat.{u} S)).obj N).
      leftDerivedCompIsoOfPreservesHomology (ModuleCat.restrictScalars f) p).hom).1
  rw [← CategoryTheory.Category.assoc, ← h]
  simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
    CategoryTheory.Category.comp_id]

/-- The actual balanced composite comparison retains every coefficient map after derivation. -/
theorem compositeOrdinaryTorIso_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (n : ℕ) :
    (letI := scalarExtension_additive f
      NatTrans.leftDerived (whiskerLeft (scalarExtension f) (coefficientTransformation f g)) n ≫
          (compositeOrdinaryTorIso f N' n).hom =
        (compositeOrdinaryTorIso f N n).hom ≫
          NatTrans.leftDerived
            ((curriedTensor (ModuleCat.{u} R)).map ((ModuleCat.restrictScalars f).map g)) n) := by
  letI := scalarExtension_additive f
  exact NatIso.leftDerived_hom_naturality
    (ordinaryCompositeIso f N) (ordinaryCompositeIso f N')
    (whiskerLeft (scalarExtension f) (coefficientTransformation f g))
    ((curriedTensor (ModuleCat.{u} R)).map ((ModuleCat.restrictScalars f).map g))
    (ordinaryCompositeIso_coefficient_naturality f g) n

end ModuleCat.DerivedTensor.ChangeOfRingsTor
