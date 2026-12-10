/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntHorseshoeRowResolutions
public import MathlibExt.Algebra.Homology.CartanEilenberg.Int

/-!
# Native integer extension of the two-horseshoe bicomplex

Only the nonnegative resolution coordinate is extended. Every original
integer degree, original differential and native row augmentation is kept.
The boundary and homology rows of the extended bicomplex are transported to
their genuine ordinary resolutions through the native extension charts.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergHorseshoesInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (P : CartanEilenbergHorseshoesInt A)

/-- Extend the actual natural resolution coordinate by zero. -/
def integerBicomplex : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  ((ComplexShape.embeddingDownNatToInt.extendFunctor C).mapHomologicalComplex
    (ComplexShape.down ℤ)).obj P.bicomplex

@[simp]
theorem integerBicomplex_X (p : ℤ) :
    P.integerBicomplex.X p =
      (P.termResolution p).complex.extend ComplexShape.embeddingDownNatToInt := rfl

/-- The native column chart assembles into the original-degree row chart. -/
def rowExtendIso (n : ℕ) : (P.integerBicomplex.flip).X (n : ℤ) ≅ P.row n :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => (P.termResolution p).complex.extendXIso
      ComplexShape.embeddingDownNatToInt rfl)
    (fun i j hij => by
      obtain rfl : j + 1 = i := hij
      change ((P.termResolution (j + 1)).complex.extendXIso
          ComplexShape.embeddingDownNatToInt rfl).hom ≫ (P.row n).d (j + 1) j =
        (extendMap (P.bicomplex.d (j + 1) j) ComplexShape.embeddingDownNatToInt).f
          (n : ℤ) ≫
          ((P.termResolution j).complex.extendXIso
            ComplexShape.embeddingDownNatToInt rfl).hom
      rw [P.row_d j n, P.bicomplex_d j]
      rw [HomologicalComplex.extendMap_f _ _ rfl]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The whole original-degree chart retains the actual resolution differential. -/
@[reassoc]
theorem rowExtendIso_naturality (i j : ℕ) :
    P.integerBicomplex.flip.d (i : ℤ) (j : ℤ) ≫ (P.rowExtendIso j).hom =
      (P.rowExtendIso i).hom ≫ P.bicomplex.flip.d i j := by
  ext p
  change ((P.termResolution p).complex.extend ComplexShape.embeddingDownNatToInt).d
      (i : ℤ) (j : ℤ) ≫
        ((P.termResolution p).complex.extendXIso
          ComplexShape.embeddingDownNatToInt rfl).hom =
    ((P.termResolution p).complex.extendXIso
      ComplexShape.embeddingDownNatToInt rfl).hom ≫ (P.termResolution p).complex.d i j
  rw [HomologicalComplex.extend_d_eq _ _ rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem rowExtendIso_boundariesMap (p : ℤ) (i j : ℕ) :
    boundariesMap (P.integerBicomplex.flip.d (i : ℤ) (j : ℤ)) p ≫
        boundariesMap (P.rowExtendIso j).hom p =
      boundariesMap (P.rowExtendIso i).hom p ≫
        boundariesMap (P.bicomplex.flip.d i j) p := by
  simpa only [boundariesMap_comp] using
    congrArg (fun f => boundariesMap f p) (P.rowExtendIso_naturality i j)

@[reassoc]
theorem rowExtendIso_homologyMap (p : ℤ) (i j : ℕ) :
    homologyMap (P.integerBicomplex.flip.d (i : ℤ) (j : ℤ)) p ≫
        homologyMap (P.rowExtendIso j).hom p =
      homologyMap (P.rowExtendIso i).hom p ≫
        homologyMap (P.bicomplex.flip.d i j) p := by
  simpa only [homologyMap_comp] using
    congrArg (fun f => homologyMap f p) (P.rowExtendIso_naturality i j)

/-- The actual original augmentation after native extension. -/
def integerAugmentation : (P.integerBicomplex.flip).X 0 ⟶ A :=
  (P.rowExtendIso 0).hom ≫ P.augmentation

@[simp]
theorem integerAugmentation_f (p : ℤ) :
    P.integerAugmentation.f p =
      ((P.termResolution p).complex.extendXIso
        ComplexShape.embeddingDownNatToInt rfl).hom ≫ (P.termResolution p).π.f 0 := rfl

/-- The actual incoming integer resolution differential is killed by the
original augmentation. -/
theorem integerAugmentation_vertical_zero (p : ℤ) :
    (P.integerBicomplex.X p).d 1 0 ≫ P.integerAugmentation.f p = 0 := by
  rw [P.integerAugmentation_f, P.integerBicomplex_X]
  rw [(P.termResolution p).complex.extend_d_eq ComplexShape.embeddingDownNatToInt
    (i := 1) (j := 0) rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [P.augmentation_vertical_zero p, comp_zero]

theorem integerBicomplex_vanishes (p q : ℤ) (hq : q < 0) :
    IsZero ((P.integerBicomplex.X p).X q) :=
  (P.termResolution p).complex.isZero_extend_X ComplexShape.embeddingDownNatToInt q
    ((ComplexShape.notMem_range_embeddingDownNatToInt_iff q).mpr hq)

theorem integerBicomplex_projective (p q : ℤ) :
    Projective ((P.integerBicomplex.X p).X q) := by
  rw [P.integerBicomplex_X]
  infer_instance

/-- Zero-normalization of the ordinary endpoint resolutions earns all zero
integer columns; the hypothesis is solely the already constructed term data. -/
theorem integerBicomplex_col_zero
    (hzero : ∀ p : ℤ, IsZero (A.X p) → ∀ n : ℕ,
      IsZero ((P.termResolution p).complex.X n))
    (p : ℤ) (hp : IsZero (A.X p)) (q : ℤ) :
    IsZero ((P.integerBicomplex.X p).X q) := by
  classical
  by_cases hq : ∃ n : ℕ, ComplexShape.embeddingDownNatToInt.f n = q
  · obtain ⟨n, hn⟩ := hq
    exact IsZero.of_iso (hzero p hp n)
      ((P.termResolution p).complex.extendXIso
        ComplexShape.embeddingDownNatToInt hn)
  · exact (P.termResolution p).complex.isZero_extend_X
      ComplexShape.embeddingDownNatToInt q (by simpa only [not_exists] using hq)

/-- The actual integer boundary row with its native resolution maps. -/
def integerBoundaryComplexIso (p : ℤ) :
    hBoundaries P.integerBicomplex p ≅ (P.boundaryResolution p).complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (boundariesFunctor C (ComplexShape.down ℤ) p).mapIso (P.rowExtendIso n) ≪≫
      P.rowBoundariesIso p n)
    (fun i j hij => by
      obtain rfl : j + 1 = i := hij
      symm
      simp only [hBoundaries, ChainComplex.of_d]
      change boundariesMap (P.integerBicomplex.flip.d ((j + 1 : ℕ) : ℤ) (j : ℤ)) p ≫
          (boundariesMap (P.rowExtendIso j).hom p ≫ (P.rowBoundariesIso p j).hom) =
        (boundariesMap (P.rowExtendIso (j + 1)).hom p ≫
          (P.rowBoundariesIso p (j + 1)).hom) ≫
            (P.boundaryResolution p).complex.d (j + 1) j
      rw [← Category.assoc, P.rowExtendIso_boundariesMap p (j + 1) j,
        Category.assoc, P.rowBoundariesIso_naturality p j]
      simp only [Category.assoc])

/-- The actual integer homology row with its native resolution maps. -/
def integerHomologyComplexIso (p : ℤ) :
    hHomologyCx P.integerBicomplex p ≅ (P.homologyResolution p).complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (homologyFunctor C (ComplexShape.down ℤ) p).mapIso (P.rowExtendIso n) ≪≫
      P.rowHomologyIso p n)
    (fun i j hij => by
      obtain rfl : j + 1 = i := hij
      symm
      change homologyMap (P.integerBicomplex.flip.d ((j + 1 : ℕ) : ℤ) (j : ℤ)) p ≫
          (homologyMap (P.rowExtendIso j).hom p ≫ (P.rowHomologyIso p j).hom) =
        (homologyMap (P.rowExtendIso (j + 1)).hom p ≫
          (P.rowHomologyIso p (j + 1)).hom) ≫
            (P.homologyResolution p).complex.d (j + 1) j
      rw [← Category.assoc, P.rowExtendIso_homologyMap p (j + 1) j,
        Category.assoc, P.rowHomologyIso_naturality p j]
      simp only [Category.assoc])

/-- The original native boundary row on the integer grid is a genuine
ordinary projective resolution. -/
def integerBoundaryResolution (p : ℤ) : ProjectiveResolution (A.boundaries p) where
  complex := hBoundaries P.integerBicomplex p
  projective n := Projective.of_iso
    ((HomologicalComplex.eval C (ComplexShape.down ℕ) n).mapIso
      (P.integerBoundaryComplexIso p)).symm inferInstance
  π := (P.integerBoundaryComplexIso p).hom ≫ (P.boundaryResolution p).π
  quasiIso := quasiIso_comp _ _ (hφ := quasiIso_of_isIso _)
    (hφ' := (P.boundaryResolution p).quasiIso)

/-- The original native homology row on the integer grid is a genuine
ordinary projective resolution. -/
def integerHomologyResolution (p : ℤ) : ProjectiveResolution (A.homology p) where
  complex := hHomologyCx P.integerBicomplex p
  projective n := Projective.of_iso
    ((HomologicalComplex.eval C (ComplexShape.down ℕ) n).mapIso
      (P.integerHomologyComplexIso p)).symm inferInstance
  π := (P.integerHomologyComplexIso p).hom ≫ (P.homologyResolution p).π
  quasiIso := quasiIso_comp _ _ (hφ := quasiIso_of_isIso _)
    (hφ' := (P.homologyResolution p).quasiIso)

@[simp]
theorem integerBoundaryResolution_π_zero (p : ℤ) :
    (P.integerBoundaryResolution p).π.f 0 = boundariesMap P.integerAugmentation p := by
  change (boundariesMap (P.rowExtendIso 0).hom p ≫
    (P.rowBoundariesIso p 0).hom) ≫ (P.boundaryResolution p).π.f 0 = _
  rw [Category.assoc, P.rowBoundariesIso_augmentation p, ← boundariesMap_comp]
  rfl

@[simp]
theorem integerHomologyResolution_π_zero (p : ℤ) :
    (P.integerHomologyResolution p).π.f 0 = homologyMap P.integerAugmentation p := by
  change (homologyMap (P.rowExtendIso 0).hom p ≫
    (P.rowHomologyIso p 0).hom) ≫ (P.homologyResolution p).π.f 0 = _
  rw [Category.assoc, P.rowHomologyIso_augmentation p, ← homologyMap_comp]
  rfl

end CategoryTheory.CartanEilenbergHorseshoesInt
