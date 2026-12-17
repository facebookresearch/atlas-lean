/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.FunctorialResolutionRows

/-!
# Genuine integer Cartan–Eilenberg resolutions from an exact resolution functor

The actual boundary and homology rows are transported to the original
projective resolutions through their native comparison isomorphisms. Their
native augmentations keep the original boundary and homology maps. The
result supplies every field of the existing integer Cartan–Eilenberg record.
The original column and native-cycle rows are genuine resolutions as well.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.ExactProjectiveResolutionFunctor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : ExactProjectiveResolutionFunctor C)

/-- Every actual nonnegative column term is projective. -/
theorem columnComplex_projective (A : ChainComplex C ℤ) (p : ℤ) (q : ℕ) :
    Projective ((colCx (D.bicomplex A) p).X q) :=
  Projective.of_iso ((HomologicalComplex.eval C (ComplexShape.down ℕ) q).mapIso
    (D.columnComplexIso A p)).symm (D.projective (A.X p) q)

/-- Every actual boundary-row term is projective. -/
theorem boundaryComplex_projective (A : ChainComplex C ℤ) (p : ℤ) (q : ℕ) :
    Projective ((hBoundaries (D.bicomplex A) p).X q) :=
  Projective.of_iso ((HomologicalComplex.eval C (ComplexShape.down ℕ) q).mapIso
    (D.boundaryComplexIso A p)).symm (D.projective (A.boundaries p) q)

/-- Every actual native-cycle-row term is projective. -/
theorem cyclesComplex_projective (A : ChainComplex C ℤ) (p : ℤ) (q : ℕ) :
    Projective ((hCycles (D.bicomplex A) p).X q) :=
  Projective.of_iso ((HomologicalComplex.eval C (ComplexShape.down ℕ) q).mapIso
    (D.cyclesComplexIso A p)).symm (D.projective (A.cycles p) q)

/-- Every actual native-homology-row term is projective. -/
theorem homologyComplex_projective (A : ChainComplex C ℤ) (p : ℤ) (q : ℕ) :
    Projective ((hHomologyCx (D.bicomplex A) p).X q) :=
  Projective.of_iso ((HomologicalComplex.eval C (ComplexShape.down ℕ) q).mapIso
    (D.homologyComplexIso A p)).symm (D.projective (A.homology p) q)

/-- The actual column, with its actual augmentation, is a native projective resolution. -/
def columnResolution (A : ChainComplex C ℤ) (p : ℤ) : ProjectiveResolution (A.X p) where
  complex := colCx (D.bicomplex A) p
  projective := D.columnComplex_projective A p
  π := (D.columnComplexIso A p).hom ≫ D.augmentation.app (A.X p)
  quasiIso := quasiIso_comp _ _ (hφ := quasiIso_of_isIso _) (hφ' := D.quasiIso (A.X p))

/-- The actual boundary row, with its actual augmentation, is a native projective resolution. -/
def boundaryResolution (A : ChainComplex C ℤ) (p : ℤ) : ProjectiveResolution (A.boundaries p) where
  complex := hBoundaries (D.bicomplex A) p
  projective := D.boundaryComplex_projective A p
  π := (D.boundaryComplexIso A p).hom ≫ D.augmentation.app (A.boundaries p)
  quasiIso := quasiIso_comp _ _ (hφ := quasiIso_of_isIso _)
    (hφ' := D.quasiIso (A.boundaries p))

/-- The actual native-cycle row, with its actual augmentation, is a native projective resolution. -/
def cyclesResolution (A : ChainComplex C ℤ) (p : ℤ) : ProjectiveResolution (A.cycles p) where
  complex := hCycles (D.bicomplex A) p
  projective := D.cyclesComplex_projective A p
  π := (D.cyclesComplexIso A p).hom ≫ D.augmentation.app (A.cycles p)
  quasiIso := quasiIso_comp _ _ (hφ := quasiIso_of_isIso _) (hφ' := D.quasiIso (A.cycles p))

/-- The actual native-homology row, with its actual augmentation, is a native projective resolution. -/
def homologyResolution (A : ChainComplex C ℤ) (p : ℤ) : ProjectiveResolution (A.homology p) where
  complex := hHomologyCx (D.bicomplex A) p
  projective := D.homologyComplex_projective A p
  π := (D.homologyComplexIso A p).hom ≫ D.augmentation.app (A.homology p)
  quasiIso := quasiIso_comp _ _ (hφ := quasiIso_of_isIso _) (hφ' := D.quasiIso (A.homology p))

/-- The original actual boundary augmentation. -/
abbrev boundaryAugmentation (A : ChainComplex C ℤ) (p : ℤ) := (D.boundaryResolution A p).π

/-- The original actual homology augmentation. -/
abbrev homologyAugmentation (A : ChainComplex C ℤ) (p : ℤ) := (D.homologyResolution A p).π

/-- The boundary augmentation in degree zero is the original induced boundary map. -/
@[simp]
theorem boundaryAugmentation_f_zero (A : ChainComplex C ℤ) (p : ℤ) :
    (D.boundaryAugmentation A p).f 0 = boundariesMap (D.bicomplexAugmentation A) p :=
  D.boundaryComplexIso_comp_augmentation_f_zero A p

/-- The homology augmentation in degree zero is the original induced homology map. -/
@[simp]
theorem homologyAugmentation_f_zero (A : ChainComplex C ℤ) (p : ℤ) :
    (D.homologyAugmentation A p).f 0 = homologyMap (D.bicomplexAugmentation A) p :=
  D.homologyComplexIso_comp_augmentation_f_zero A p

/-- All original fields of the existing integer Cartan–Eilenberg record,
constructed from the actual exact resolution functor. -/
def cartanEilenberg (A : ChainComplex C ℤ) : CartanEilenbergResolutionInt A where
  bicomplex := D.bicomplex A
  vanishes := D.bicomplex_vanishes A
  col_zero := D.bicomplex_col_zero A
  projective := D.bicomplex_projective A
  aug := D.bicomplexAugmentation A
  aug_vertical_zero := D.bicomplexAugmentation_vertical_zero A
  boundariesAug := D.boundaryAugmentation A
  homologyAug := D.homologyAugmentation A
  boundaries_aug_zero := D.boundaryAugmentation_f_zero A
  homology_aug_zero := D.homologyAugmentation_f_zero A
  boundaries_resolution p := ⟨D.boundaryResolution A p, rfl, rfl⟩
  homology_resolution p := ⟨D.homologyResolution A p, rfl, rfl⟩

/-- The record retains the original native bicomplex. -/
@[simp]
theorem cartanEilenberg_bicomplex (A : ChainComplex C ℤ) :
    (D.cartanEilenberg A).bicomplex = D.bicomplex A := rfl

/-- The record retains the original row augmentation. -/
@[simp]
theorem cartanEilenberg_aug (A : ChainComplex C ℤ) :
    (D.cartanEilenberg A).aug = D.bicomplexAugmentation A := rfl

/-- The actual strict functor map between the constructed Cartan–Eilenberg bicomplexes. -/
def cartanEilenbergMap {A B : ChainComplex C ℤ} (f : A ⟶ B) :
    (D.cartanEilenberg A).bicomplex ⟶ (D.cartanEilenberg B).bicomplex :=
  D.bicomplexFunctor.map f

/-- Identity original maps retain the actual identity bicomplex map. -/
@[simp]
theorem cartanEilenbergMap_id (A : ChainComplex C ℤ) :
    D.cartanEilenbergMap (𝟙 A) = 𝟙 (D.cartanEilenberg A).bicomplex :=
  D.bicomplexFunctor.map_id A

/-- Composition of original maps is preserved strictly by the actual bicomplex functor. -/
@[reassoc]
theorem cartanEilenbergMap_comp {A B E : ChainComplex C ℤ} (f : A ⟶ B) (g : B ⟶ E) :
    D.cartanEilenbergMap (f ≫ g) = D.cartanEilenbergMap f ≫ D.cartanEilenbergMap g :=
  D.bicomplexFunctor.map_comp f g

/-- The strict functor map retains the original actual augmentation square. -/
@[reassoc]
theorem cartanEilenbergMap_comp_aug {A B : ChainComplex C ℤ} (f : A ⟶ B) :
    colZeroMap (D.cartanEilenbergMap f) ≫ (D.cartanEilenberg B).aug =
      (D.cartanEilenberg A).aug ≫ f := D.bicomplexMap_comp_augmentation f

/-- The actual selected column resolution has exactly the record's original augmentation. -/
theorem columnResolution_π (A : ChainComplex C ℤ) (p : ℤ) :
    (D.columnResolution A p).π = (D.cartanEilenberg A).columnAugmentation p := by
  apply (ChainComplex.toSingle₀Equiv (colCx (D.bicomplex A) p) (A.X p)).injective
  apply Subtype.ext
  change (D.columnResolution A p).π.f 0 = ((D.cartanEilenberg A).columnAugmentation p).f 0
  rw [CartanEilenbergResolutionInt.columnAugmentation_f_zero]
  exact D.columnComplexIso_comp_augmentation_f_zero A p

/-- The actual selected native-cycle resolution has exactly the record's original augmentation. -/
theorem cyclesResolution_π (A : ChainComplex C ℤ) (p : ℤ) :
    (D.cyclesResolution A p).π = (D.cartanEilenberg A).cyclesAugmentation p := by
  apply (ChainComplex.toSingle₀Equiv (hCycles (D.bicomplex A) p) (A.cycles p)).injective
  apply Subtype.ext
  change (D.cyclesResolution A p).π.f 0 = ((D.cartanEilenberg A).cyclesAugmentation p).f 0
  rw [CartanEilenbergResolutionInt.cyclesAugmentation_f_zero]
  exact D.cyclesComplexIso_comp_augmentation_f_zero A p

end CategoryTheory.ExactProjectiveResolutionFunctor
