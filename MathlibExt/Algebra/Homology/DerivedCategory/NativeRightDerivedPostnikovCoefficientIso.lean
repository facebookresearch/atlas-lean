/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovGradedCoefficient
import Mathlib.Tactic

/-!
# Actual coefficient isomorphisms of native Postnikov families

An isomorphism of the original additive coefficient functors induces an
isomorphism of their actual native Postnikov spectral-object functors.
Every fixed-page and finite image-filtration comparison uses the same
computed coefficient transformations. Its inverse comes from the original
inverse coefficient map, with both round trips earned from native identity
and composition laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The original inverse coefficient map supplies the inverse of the
actual native spectral-object family comparison. -/
def nativeRightDerivedPostnikovCoefficientNatIso (e : F ≅ G) :
    nativeRightDerivedPostnikovSpectralObjectFunctor F ≅
      nativeRightDerivedPostnikovSpectralObjectFunctor G where
  hom := nativeRightDerivedPostnikovCoefficientNatTrans e.hom
  inv := nativeRightDerivedPostnikovCoefficientNatTrans e.inv
  hom_inv_id := by
    rw [← nativeRightDerivedPostnikovCoefficientNatTrans_comp, e.hom_inv_id,
      nativeRightDerivedPostnikovCoefficientNatTrans_id]
  inv_hom_id := by
    rw [← nativeRightDerivedPostnikovCoefficientNatTrans_comp, e.inv_hom_id,
      nativeRightDerivedPostnikovCoefficientNatTrans_id]

/-- The original coefficient isomorphism induces an actual fixed-page
isomorphism through the existing native page functor. -/
def nativeRightDerivedPostnikovCoefficientPageNatIso
    (e : F ≅ G) (r : ℤ) (hr : 2 ≤ r) :
    nativeRightDerivedPostnikovPageFunctor F r hr ≅
      nativeRightDerivedPostnikovPageFunctor G r hr :=
  Functor.isoWhiskerRight (nativeRightDerivedPostnikovCoefficientNatIso e)
    (Abelian.SpectralObject.spectralObjectPageFunctor
      Abelian.SpectralObject.coreE₂Cohomological r hr)

/-- Every fixed page retains the original computed coefficient map as its hom. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientPageNatIso_hom
    (e : F ≅ G) (r : ℤ) (hr : 2 ≤ r) :
    (nativeRightDerivedPostnikovCoefficientPageNatIso e r hr).hom =
      nativeRightDerivedPostnikovCoefficientPageNatTrans e.hom r hr := rfl

/-- Every fixed page retains the original inverse coefficient map as its inv. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientPageNatIso_inv
    (e : F ≅ G) (r : ℤ) (hr : 2 ≤ r) :
    (nativeRightDerivedPostnikovCoefficientPageNatIso e r hr).inv =
      nativeRightDerivedPostnikovCoefficientPageNatTrans e.inv r hr := rfl

/-- The original coefficient isomorphism induces a natural isomorphism
of the complete actual finite image-filtration functors. -/
def nativeRightDerivedPostnikovFilteredCoefficientNatIso
    (e : F ≅ G) (n : ℤ) :
    nativeRightDerivedPostnikovFilteredFunctor F n ≅
      nativeRightDerivedPostnikovFilteredFunctor G n where
  hom := nativeRightDerivedPostnikovFilteredCoefficientNatTrans e.hom n
  inv := nativeRightDerivedPostnikovFilteredCoefficientNatTrans e.inv n
  hom_inv_id := by
    rw [← nativeRightDerivedPostnikovFilteredCoefficientNatTrans_comp, e.hom_inv_id,
      nativeRightDerivedPostnikovFilteredCoefficientNatTrans_id]
  inv_hom_id := by
    rw [← nativeRightDerivedPostnikovFilteredCoefficientNatTrans_comp, e.inv_hom_id,
      nativeRightDerivedPostnikovFilteredCoefficientNatTrans_id]

/-- Each original filtered component is the same computed pointwise
coefficient isomorphism, with its original underlying map and inverse. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredCoefficientNatIso_app
    (e : F ≅ G) (X : DerivedCategory.Plus C) (n : ℤ) :
    (nativeRightDerivedPostnikovFilteredCoefficientNatIso e n).app X =
      nativeRightDerivedPostnikovFilteredCoefficientIso e X n := by
  apply Iso.ext
  rfl

end CategoryTheory.Functor
