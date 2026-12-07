/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.DerivedProjection

/-!
# Concrete representative computations for nonflat derived base change

The full-derived projection formula is natural on every coefficient object. This file
records its actual representative computations and inverse roof maps. Scalar restriction is
exact, while extension is applied only to the actual projective complex. The source and
target computations are built from native localization comparisons rather than supplied
output isomorphisms. Coefficient complexes and coefficient roofs may be unbounded.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u

namespace ModuleCat.DerivedTensor.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S]
variable [HasDerivedCategory (ModuleCat.{u} R)] [HasDerivedCategory (ModuleCat.{u} S)]

/-- The restricted base-changed tensor functor computes its actual tensor total on every
unbounded target coefficient representative. -/
def restrictedExtendedTensorComputation (f : R →+* S) (P : Complex R) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    DerivedCategory.Q ⋙ baseChangedTensor f P d ⋙ derivedRestriction f ≅
      tensorTotalLeft ((extension f).obj P) ⋙ restriction f ⋙ DerivedCategory.Q := by
  letI := extended_uniform_isKFlat f P d
  exact Functor.isoWhiskerRight (localizedTensorComputation ((extension f).obj P))
      (derivedRestriction f) ≪≫
    Functor.isoWhiskerLeft (tensorTotalLeft ((extension f).obj P))
      (derivedRestrictionComputation f)

/-- Original tensor on restricted coefficients has its actual localized tensor computation. -/
def originalRestrictedTensorComputation (f : R →+* S) (P : Complex R) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    DerivedCategory.Q ⋙ derivedRestriction f ⋙ boundedProjectiveLocalizedTensor P d ≅
      restriction f ⋙ tensorTotalLeft P ⋙ DerivedCategory.Q := by
  letI := boundedProjective_uniform_isKFlat P d
  exact Functor.isoWhiskerRight (derivedRestrictionComputation f) (localizedTensorLeft P) ≪≫
    Functor.isoWhiskerLeft (restriction f) (localizedTensorComputation P)

/-- The full-derived projection map on an actual coefficient complex is the actual balanced
tensor-total map conjugated by the earned localization computation maps. -/
theorem derivedProjectionFormula_app (f : R →+* S) (P : Complex R) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] (L : Complex S) :
    (derivedProjectionFormula f P d).hom.app (DerivedCategory.Q.obj L) =
      (restrictedExtendedTensorComputation f P d).hom.app L ≫
        DerivedCategory.Q.map (restrictionTensorIso f P L).hom ≫
          (originalRestrictedTensorComputation f P d).inv.app L := by
  letI := boundedProjective_uniform_isKFlat P d
  letI := extended_uniform_isKFlat f P d
  dsimp only [derivedProjectionFormula]
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  rfl

/-- Exact restriction computes an inverse coefficient QI by its actual inverse localized
restricted map. No scalar-flatness assertion about extension is used. -/
theorem derivedRestriction_inverse_map (f : R →+* S)
    {L L' : Complex S} (q : L ⟶ L') [QuasiIso q] :
    (derivedRestriction f).map (inv (DerivedCategory.Q.map q)) =
      (derivedRestrictionComputation f).hom.app L' ≫
        inv (DerivedCategory.Q.map ((restriction f).map q)) ≫
          (derivedRestrictionComputation f).inv.app L := by
  letI : QuasiIso ((restriction f).map q) := restriction_map_quasiIso.{u, u, 0} f q
  apply (cancel_epi ((derivedRestriction f).map (DerivedCategory.Q.map q))).1
  rw [← Functor.map_comp, IsIso.hom_inv_id, Functor.map_id,
    scalarDerivedRestriction_map.{u, u, 0} f q]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, IsIso.hom_inv_id_assoc,
    Iso.hom_inv_id_app]

/-- Every actual target-ring coefficient roof is restricted by its actual roof maps.
All source, intermediate and target complexes may be unbounded. -/
theorem derivedRestriction_roof_map (f : R →+* S)
    {L A B : Complex S} (q : L ⟶ A) [QuasiIso q] (g : L ⟶ B) :
    (derivedRestriction f).map (inv (DerivedCategory.Q.map q) ≫ DerivedCategory.Q.map g) =
      (derivedRestrictionComputation f).hom.app A ≫
        inv (DerivedCategory.Q.map ((restriction f).map q)) ≫
          DerivedCategory.Q.map ((restriction f).map g) ≫
            (derivedRestrictionComputation f).inv.app B := by
  rw [Functor.map_comp, derivedRestriction_inverse_map f q,
    scalarDerivedRestriction_map.{u, u, 0} f g]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

/-- Earned representative computation of the actual base-changed projective tensor. -/
def baseChangedTensorComputationObj (f : R →+* S) (P : Complex R) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] (L : Complex S) :
    (baseChangedTensor f P d).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (((extension f).obj P) ⊗ L) := by
  letI := extended_uniform_isKFlat f P d
  exact localizedTensorComputationObj ((extension f).obj P) L

/-- The actual base-changed fixed tensor functor computes every unbounded coefficient roof
with its extended projective complex. Its coefficient QI is preserved by earned target-ring
K-flatness, not by an assumption on the scalar homomorphism. -/
theorem baseChangedTensor_roof_map (f : R →+* S) (P : Complex R) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)]
    {L A B : Complex S} (q : L ⟶ A) [QuasiIso q] (g : L ⟶ B) :
    (baseChangedTensor f P d).map (inv (DerivedCategory.Q.map q) ≫ DerivedCategory.Q.map g) =
      (baseChangedTensorComputationObj f P d A).hom ≫
        inv (DerivedCategory.Q.map (((extension f).obj P) ◁ q)) ≫
          DerivedCategory.Q.map (((extension f).obj P) ◁ g) ≫
            (baseChangedTensorComputationObj f P d B).inv := by
  letI := extended_uniform_isKFlat f P d
  exact localizedTensorComputation_roof ((extension f).obj P) q g

end ModuleCat.DerivedTensor.BaseChange
