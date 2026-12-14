/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductLayerExact
public import MathlibExt.Algebra.Homology.ResolutionProductLayerDegree

/-!
# The actual off-diagonal layer differential

The degreewise section, original total differential, and next layer projection
retain exactly the vertical component of the original bicomplex. The scalar
is the original totalization coefficient `q.negOnePow`; the horizontal
component is killed by the actual layer projection.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- The actual off-diagonal matrix component of the adjacent-tail sequence. -/
def resolutionLayerBoundaryMatrix (p q : ℤ) :
    letI := K.hasTotal_resolutionSingleLayer p
    letI := K.hasTotal_resolutionSingleLayer (p + 1)
    ((K.resolutionSingleLayer (p + 1)).total (ComplexShape.down ℤ)).X (q + (p + 1)) ⟶
      ((K.resolutionSingleLayer p).total (ComplexShape.down ℤ)).X (q + p) := by
  letI := K.hasTotal_resolutionSingleLayer p
  letI := K.hasTotal_resolutionSingleLayer (p + 1)
  letI := K.hasTotal_resolutionTail p
  letI := K.hasTotal_resolutionTail (p + 1)
  exact (total.map (K.resolutionSingleLayerToTail (p + 1)) (ComplexShape.down ℤ)).f
      (q + (p + 1)) ≫
    K.resolutionLayerTotalCutSection p (q + (p + 1)) ≫
    ((K.resolutionTail p).total (ComplexShape.down ℤ)).d (q + (p + 1)) (q + p) ≫
    K.resolutionLayerTotalRetraction p (q + p)

/-- Under the actual single-coordinate identifications, the off-diagonal
matrix is precisely the original signed vertical differential. -/
theorem resolutionLayerBoundaryMatrix_eq_vertical (p q : ℤ) :
    letI := K.hasTotal_resolutionSingleLayer p
    letI := K.hasTotal_resolutionSingleLayer (p + 1)
    (K.resolutionLayerTotalDegreeIsoOfSum (p + 1) q (q + (p + 1)) rfl).inv ≫
        K.resolutionLayerBoundaryMatrix p q ≫
        (K.resolutionLayerTotalDegreeIsoOfSum p q (q + p) rfl).hom =
      q.negOnePow • (K.X q).d (p + 1) p := by
  letI := K.hasTotal_resolutionSingleLayer p
  letI := K.hasTotal_resolutionSingleLayer (p + 1)
  letI := K.hasTotal_resolutionTail p
  letI := K.hasTotal_resolutionTail (p + 1)
  let T := K.resolutionTail p
  let r := K.resolutionLayerTotalRetraction p (q + p)
  let e := K.resolutionLayerTotalDegreeIsoOfSum p q (q + p) rfl
  have hh : T.d₁ (ComplexShape.down ℤ) q (p + 1) (q + p) ≫ r = 0 := by
    rw [T.d₁_eq (ComplexShape.down ℤ) (show (ComplexShape.down ℤ).Rel q (q - 1) by
      change q - 1 + 1 = q; omega) (p + 1) (q + p) (by
        change q - 1 + (p + 1) = q + p; omega)]
    change (1 • (_ ≫ T.ιTotal (ComplexShape.down ℤ) (q - 1) (p + 1) (q + p) _)) ≫ r = 0
    rw [one_smul, Category.assoc, ιTotal_resolutionLayerTotalRetraction]
    simp only [resolutionLayerRetractionf, dif_neg (show p + 1 ≠ p by omega),
      zero_comp, comp_zero]
  have hv : ((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE p).op).f (p + 1) ≫
      T.d₂ (ComplexShape.down ℤ) q (p + 1) (q + p) ≫ r ≫ e.hom =
        q.negOnePow • (K.X q).d (p + 1) p := by
    rw [T.d₂_eq (ComplexShape.down ℤ) q
      (show (ComplexShape.down ℤ).Rel (p + 1) p by change p + 1 = p + 1; rfl)
      (q + p) rfl]
    change _ ≫ (q.negOnePow • (_ ≫ T.ιTotal (ComplexShape.down ℤ) q p (q + p) rfl)) ≫
      r ≫ e.hom = _
    rw [Linear.comp_units_smul, Linear.units_smul_comp, Linear.units_smul_comp]
    congr 1
    rw [Category.assoc, Category.assoc, ιTotal_resolutionLayerTotalRetraction]
    simp only [resolutionLayerRetractionf, dif_pos rfl, Category.assoc]
    rw [ιTotal_resolutionLayerTotalDegreeIsoOfSum_hom,
      Iso.inv_hom_id_assoc]
    rw [← Category.assoc,
      ((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE p).op).comm (p + 1) p,
      Category.assoc, HomologicalComplex.resolutionTruncProjectionSection _ _ _ le_rfl,
      Category.comp_id]
  rw [resolutionLayerTotalDegreeIsoOfSum_inv]
  simp only [resolutionLayerBoundaryMatrix, Category.assoc]
  rw [ιTotal_map_assoc, HomologicalComplex.singleToResolutionStupidTrunc_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [ιTotal_resolutionLayerTotalCutSection_assoc]
  simp only [resolutionNextCutSectionf, Category.assoc]
  rw [← Category.assoc
      (((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE (p + 1)).op).f (p + 1))
      ((K.X q).ιStupidTruncf (ComplexShape.embeddingUpIntGE (p + 1)).op (p + 1)),
    HomologicalComplex.resolutionTruncProjectionSection _ _ _ le_rfl, Category.id_comp]
  change _ ≫ (T.ιTotal (ComplexShape.down ℤ) q (p + 1) (q + (p + 1)) rfl ≫
      (T.D₁ (ComplexShape.down ℤ) (q + (p + 1)) (q + p) +
        T.D₂ (ComplexShape.down ℤ) (q + (p + 1)) (q + p))) ≫ r ≫ e.hom = _
  rw [comp_add, T.ι_D₁, T.ι_D₂, comp_add, add_comp, add_comp]
  rw [Category.assoc, hh, comp_zero, zero_comp, zero_add]
  exact hv

end HomologicalComplex₂
