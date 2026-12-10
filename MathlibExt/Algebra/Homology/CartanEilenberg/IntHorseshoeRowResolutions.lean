/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntHorseshoeRowHomology
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex

/-!
# The actual boundary and homology row resolutions

The native row objects and native resolution maps form genuine projective
resolutions. Their augmentations are the maps induced by the original
bicomplex augmentation, as equalities of degree-zero components.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.CartanEilenbergHorseshoesInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (P : CartanEilenbergHorseshoesInt A)

/-- The actual boundary objects with the actual resolution maps. -/
def rowBoundariesComplex (p : ℤ) : ChainComplex C ℕ :=
  ((boundariesFunctor C (ComplexShape.down ℤ) p).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj P.bicomplex.flip

/-- The actual homology objects with the actual resolution maps. -/
def rowHomologyComplex (p : ℤ) : ChainComplex C ℕ :=
  P.bicomplex.flip.verticalHomologyComplexOfShapes p

/-- The whole boundary row is the ordinary chosen boundary resolution. -/
def rowBoundariesComplexIso (p : ℤ) :
    P.rowBoundariesComplex p ≅ (P.boundaryResolution p).complex :=
  HomologicalComplex.Hom.isoOfComponents (fun n => P.rowBoundariesIso p n)
    (fun i j hij => by
      obtain rfl : j + 1 = i := hij
      exact (P.rowBoundariesIso_naturality p j).symm)

/-- The whole homology row is the ordinary chosen homology resolution. -/
def rowHomologyComplexIso (p : ℤ) :
    P.rowHomologyComplex p ≅ (P.homologyResolution p).complex :=
  HomologicalComplex.Hom.isoOfComponents (fun n => P.rowHomologyIso p n)
    (fun i j hij => by
      obtain rfl : j + 1 = i := hij
      exact (P.rowHomologyIso_naturality p j).symm)

/-- A genuine resolution on the actual native boundary row. -/
def actualBoundaryResolution (p : ℤ) : ProjectiveResolution (A.boundaries p) where
  complex := P.rowBoundariesComplex p
  projective n := Projective.of_iso (P.rowBoundariesIso p n).symm inferInstance
  π := (P.rowBoundariesComplexIso p).hom ≫ (P.boundaryResolution p).π
  quasiIso := quasiIso_comp _ _ (hφ := quasiIso_of_isIso _)
    (hφ' := (P.boundaryResolution p).quasiIso)

/-- A genuine resolution on the actual native homology row. -/
def actualHomologyResolution (p : ℤ) : ProjectiveResolution (A.homology p) where
  complex := P.rowHomologyComplex p
  projective n := Projective.of_iso (P.rowHomologyIso p n).symm inferInstance
  π := (P.rowHomologyComplexIso p).hom ≫ (P.homologyResolution p).π
  quasiIso := quasiIso_comp _ _ (hφ := quasiIso_of_isIso _)
    (hφ' := (P.homologyResolution p).quasiIso)

@[simp]
theorem actualBoundaryResolution_π_zero (p : ℤ) :
    (P.actualBoundaryResolution p).π.f 0 = boundariesMap P.augmentation p :=
  P.rowBoundariesIso_augmentation p

@[simp]
theorem actualHomologyResolution_π_zero (p : ℤ) :
    (P.actualHomologyResolution p).π.f 0 = homologyMap P.augmentation p :=
  P.rowHomologyIso_augmentation p

end CategoryTheory.CartanEilenbergHorseshoesInt
