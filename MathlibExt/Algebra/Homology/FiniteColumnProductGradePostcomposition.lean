/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FiniteColumnProductTailPostcomposition
public import MathlibExt.Algebra.Homology.ResolutionProductTailFiniteColumns
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Exact target comparison of physical product-total grades

The actual tail-to-total homology square induces native image comparisons.
These compare the original image inclusions and their cokernel projections,
giving the physical grade isomorphism. Finite-column support then compares
the genuine initial infinity objects and retains the original grade arrow.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence
open HomologicalComplex HomologicalComplex₂.ResolutionProductTailCommonBoundary

universe uD vD uE vE

namespace HomologicalComplex₂

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))
  (b : ℤ) (hupper : ∀ q r : ℤ, b ≤ r → IsZero ((K.X q).X r))

local notation "KH" => H.op.mapBicomplexInt K
local instance : KH.HasTotal (.down ℤ) := hasTotal_map_of_finiteColumns K H hz b hupper

/-- The original tail-to-total square gives the actual comparison of homology images. -/
def finiteColumnTotalImageIso (p n : ℤ) : H.obj (imagePiece K p n) ≅ imagePiece KH p n := by
  let a : Arrow.mk (H.map (toTotal K p n)) ≅ Arrow.mk (toTotal KH p n) :=
    Arrow.isoMk (finiteColumnProductTailHomologyIso K H hz b hupper p n)
      (finiteColumnProductTotalHomologyIso K H hz b hupper n)
        (finiteColumnProductTailHomologyIso_toTotal K H hz b hupper p n).symm
  letI : IsIso (image.map a.hom) :=
    ⟨⟨image.map a.inv,
      ⟨by rw [← image.map_comp, a.hom_inv_id, image.map_id],
        by rw [← image.map_comp, a.inv_hom_id, image.map_id]⟩⟩⟩
  exact (PreservesImage.iso H (toTotal K p n)).symm ≪≫ asIso (image.map a.hom)

/-- The image comparison retains the original inclusion into total cohomology. -/
@[reassoc]
theorem finiteColumnTotalImageIso_ι (p n : ℤ) :
    (finiteColumnTotalImageIso K H hz b hupper p n).hom ≫ image.ι (toTotal KH p n) =
      H.map (image.ι (toTotal K p n)) ≫
        (finiteColumnProductTotalHomologyIso K H hz b hupper n).hom := by
  let a : Arrow.mk (H.map (toTotal K p n)) ≅ Arrow.mk (toTotal KH p n) :=
    Arrow.isoMk (finiteColumnProductTailHomologyIso K H hz b hupper p n)
      (finiteColumnProductTotalHomologyIso K H hz b hupper n)
        (finiteColumnProductTailHomologyIso_toTotal K H hz b hupper p n).symm
  change ((PreservesImage.iso H (toTotal K p n)).inv ≫ image.map a.hom) ≫
    image.ι (toTotal KH p n) = _
  rw [Category.assoc, image.map_ι, ← Category.assoc, PreservesImage.inv_comp_image_ι_map]

/-- The same comparison retains the original factor through the image. -/
@[reassoc]
theorem finiteColumnTotalImageIso_factor (p n : ℤ) :
    H.map (factorThruImage (toTotal K p n)) ≫
        (finiteColumnTotalImageIso K H hz b hupper p n).hom =
      (finiteColumnProductTailHomologyIso K H hz b hupper p n).hom ≫
        factorThruImage (toTotal KH p n) := by
  apply (cancel_mono (image.ι (toTotal KH p n))).1
  simp only [Category.assoc, finiteColumnTotalImageIso_ι]
  rw [← Category.assoc, ← Functor.map_comp, image.fac,
    finiteColumnProductTailHomologyIso_toTotal K H hz b hupper p n]
  simp only [Category.assoc, image.fac]

/-- Exact target transport compares the actual adjacent homology-image inclusions. -/
@[reassoc]
theorem finiteColumnTotalImageIso_step (p n : ℤ) :
    H.map (imageStep K p n) ≫ (finiteColumnTotalImageIso K H hz b hupper p n).hom =
      (finiteColumnTotalImageIso K H hz b hupper (p + 1) n).hom ≫ imageStep KH p n := by
  apply (cancel_mono (image.ι (toTotal KH p n))).1
  simp only [Category.assoc, finiteColumnTotalImageIso_ι, imageStep_ι]
  rw [← Category.assoc, ← Functor.map_comp, imageStep_ι]

/-- Native image and cokernel comparisons earn the physical homology-grade isomorphism. -/
def finiteColumnProductGradeIso (p n : ℤ) : H.obj (grade K p n) ≅ grade KH p n :=
  PreservesCokernel.iso H (imageStep K p n) ≪≫
    cokernel.mapIso (H.map (imageStep K p n)) (imageStep KH p n)
      (finiteColumnTotalImageIso K H hz b hupper (p + 1) n)
      (finiteColumnTotalImageIso K H hz b hupper p n)
        (finiteColumnTotalImageIso_step K H hz b hupper p n)

/-- The grade comparison preserves the original cokernel projection. -/
@[reassoc]
theorem finiteColumnProductGradeIso_π (p n : ℤ) :
    H.map (cokernel.π (imageStep K p n)) ≫ (finiteColumnProductGradeIso K H hz b hupper p n).hom =
      (finiteColumnTotalImageIso K H hz b hupper p n).hom ≫ cokernel.π (imageStep KH p n) := by
  change H.map (cokernel.π (imageStep K p n)) ≫
    ((PreservesCokernel.iso H (imageStep K p n)).hom ≫
      cokernel.map (H.map (imageStep K p n)) (imageStep KH p n)
        (finiteColumnTotalImageIso K H hz b hupper (p + 1) n).hom
        (finiteColumnTotalImageIso K H hz b hupper p n).hom
          (finiteColumnTotalImageIso_step K H hz b hupper p n)) = _
  rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_map]

/-- The original tail-homology cover of the physical grade retains its native factor and projection. -/
@[reassoc]
theorem finiteColumnProductGradeIso_cover (p n : ℤ) :
    H.map (factorThruImage (toTotal K p n) ≫ cokernel.π (imageStep K p n)) ≫
        (finiteColumnProductGradeIso K H hz b hupper p n).hom =
      (finiteColumnProductTailHomologyIso K H hz b hupper p n).hom ≫
        factorThruImage (toTotal KH p n) ≫ cokernel.π (imageStep KH p n) := by
  rw [Functor.map_comp, Category.assoc, finiteColumnProductGradeIso_π,
    ← Category.assoc, finiteColumnTotalImageIso_factor, Category.assoc]

variable [HasCountableProducts D] [LocallySmall.{vD} D] [WellPowered.{vD} D]
  [HasWidePullbacks.{vD} D] [HasCoproducts.{vD} D]
  [HasCountableProducts E] [LocallySmall.{vE} E] [WellPowered.{vE} E]
  [HasWidePullbacks.{vE} E] [HasCoproducts.{vE} E]

/-- Actual finite-column grade isomorphisms compare the genuine initial infinity objects. -/
def finiteColumnInitialInfinityIso (p q : ℤ) :
    H.obj (initialPageInfinity K.dualResolutionTailSpectralSequence (p, q)) ≅
      initialPageInfinity KH.dualResolutionTailSpectralSequence (p, q) :=
  H.mapIso (initialInfinityGradeIsoOfUpperSupport K hz b hupper p q) ≪≫
    finiteColumnProductGradeIso K H hz b hupper p (p + q) ≪≫
      (initialInfinityGradeIsoOfUpperSupport KH
        (fun i r hr => H.op.map_isZero (hz i r hr)) b
        (fun i r hr => H.op.map_isZero (hupper i r hr)) p q).symm

/-- The infinity comparison retains the original physical-grade arrow. -/
@[reassoc]
theorem finiteColumnInitialInfinityIso_grade (p q : ℤ) :
    H.map (gradeToInitialInfinity K hz p q) ≫
        (finiteColumnInitialInfinityIso K H hz b hupper p q).hom =
      (finiteColumnProductGradeIso K H hz b hupper p (p + q)).hom ≫
        gradeToInitialInfinity KH (fun i r hr => H.op.map_isZero (hz i r hr)) p q := by
  let s := initialInfinityGradeIsoOfUpperSupport K hz b hupper p q
  let t := initialInfinityGradeIsoOfUpperSupport KH
    (fun i r hr => H.op.map_isZero (hz i r hr)) b
    (fun i r hr => H.op.map_isZero (hupper i r hr)) p q
  change (H.mapIso s).inv ≫ ((H.mapIso s).hom ≫
    ((finiteColumnProductGradeIso K H hz b hupper p (p + q)).hom ≫ t.inv)) = _
  simp only [Iso.inv_hom_id_assoc]

end HomologicalComplex₂
