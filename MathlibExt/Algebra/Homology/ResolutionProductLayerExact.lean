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

public import MathlibExt.Algebra.Homology.ResolutionProductLayer
public import MathlibExt.Algebra.Homology.TotalDegreewiseSplit

/-!
# Exactness of adjacent resolution-product tails

The adjacent cut has an actual degreewise section, and its kernel is the
single layer at the original cutoff. The component splittings retain the
native single-complex map and truncation maps. Applying their diagonal
coproduct universal properties gives the short exact sequence of the actual
totals.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- On the range of the embedding, the original object is retained by
the actual truncation projection and its objectwise section. -/
theorem stupidTruncProjectionSection_of_mem
    {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J}
    (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff]
    (j : J) (hj : ∃ i, e.f i = j) :
    K.πStupidTruncf e j ≫ K.ιStupidTruncf e j = 𝟙 (K.X j) := by
  obtain ⟨i, rfl⟩ := hj
  rw [πStupidTruncf_eq, ιStupidTruncf_eq]
  exact Iso.inv_hom_id _

/-- Every integer at or above the actual cutoff is retained by the
original native truncation maps. -/
theorem resolutionTruncProjectionSection (K : ChainComplex C ℤ)
    (a r : ℤ) (har : a ≤ r) :
    (K.πStupidTrunc (ComplexShape.embeddingUpIntGE a).op).f r ≫
        K.ιStupidTruncf (ComplexShape.embeddingUpIntGE a).op r = 𝟙 (K.X r) := by
  apply stupidTruncProjectionSection_of_mem
  obtain ⟨n, hn⟩ := Int.le.dest har
  exact ⟨n, hn⟩

end HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))

/-- The original single-layer map and adjacent cut in one component. -/
abbrev resolutionLayerComponentShortComplex (a q r : ℤ) : ShortComplex C :=
  bicomplexComponentShortComplex (K.resolutionSingleLayerToTail a)
    (K.resolutionTailMap a (a + 1) (by omega))
    (K.resolutionSingleLayerToTail_comp_nextCut a) q r

/-- The degreewise retraction onto the single layer. The original native
objectwise truncation section supplies its only nonzero component. -/
def resolutionLayerRetractionf (a q r : ℤ) :
    ((K.resolutionTail a).X q).X r ⟶ ((K.resolutionSingleLayer a).X q).X r := by
  by_cases hr : r = a
  · subst r
    exact (K.X q).ιStupidTruncf (ComplexShape.embeddingUpIntGE a).op a ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) a ((K.X q).X a)).inv
  · exact 0

/-- The adjacent cut's actual degreewise section retains the native
objectwise inclusion and original truncation projection. -/
def resolutionNextCutSectionf (a q r : ℤ) :
    ((K.resolutionTail (a + 1)).X q).X r ⟶ ((K.resolutionTail a).X q).X r :=
  (K.X q).ιStupidTruncf (ComplexShape.embeddingUpIntGE (a + 1)).op r ≫
    ((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE a).op).f r

/-- The actual component splitting is derived from the two cutoff maps
and the single-layer map, in every integer coordinate. -/
def resolutionLayerComponentSplitting (a q r : ℤ) :
    (K.resolutionLayerComponentShortComplex a q r).Splitting where
  r := K.resolutionLayerRetractionf a q r
  s := K.resolutionNextCutSectionf a q r
  f_r := by
    by_cases hr : r = a
    · subst r
      change ((K.X q).singleToResolutionStupidTrunc a).f a ≫
        K.resolutionLayerRetractionf a q a = 𝟙 _
      rw [HomologicalComplex.singleToResolutionStupidTrunc_f_self]
      simp only [resolutionLayerRetractionf, dif_pos rfl, Category.assoc]
      rw [← Category.assoc
        (((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE a).op).f a)
        ((K.X q).ιStupidTruncf (ComplexShape.embeddingUpIntGE a).op a),
        HomologicalComplex.resolutionTruncProjectionSection _ _ _ le_rfl,
        Category.id_comp, Iso.hom_inv_id]
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) a
        ((K.X q).X a) r hr).eq_of_src _ _
  s_g := by
    by_cases hr : a + 1 ≤ r
    · change ((K.X q).ιStupidTruncf (ComplexShape.embeddingUpIntGE (a + 1)).op r ≫
          ((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE a).op).f r) ≫
        ((K.X q).ιStupidTruncf (ComplexShape.embeddingUpIntGE a).op r ≫
          ((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE (a + 1)).op).f r) = 𝟙 _
      simp only [Category.assoc]
      rw [← Category.assoc
        (((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE a).op).f r)
        ((K.X q).ιStupidTruncf (ComplexShape.embeddingUpIntGE a).op r),
        HomologicalComplex.resolutionTruncProjectionSection _ a r (by omega),
        Category.id_comp]
      exact HomologicalComplex.stupidTruncSection_retraction _ _ _
    · exact ((K.X q).isZero_stupidTrunc_X
        (ComplexShape.embeddingUpIntGE (a + 1)).op r (fun n hn => by
          change a + 1 + (n : ℤ) = r at hn
          omega)).eq_of_src _ _
  id := by
    by_cases hbelow : r < a
    · exact ((K.X q).isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE a).op r
        (fun n hn => by
          change a + (n : ℤ) = r at hn
          omega)).eq_of_src _ _
    · by_cases hr : r = a
      · subst r
        have hnext : IsZero (((K.resolutionTail (a + 1)).X q).X a) :=
          (K.X q).isZero_stupidTrunc_X
            (ComplexShape.embeddingUpIntGE (a + 1)).op a (fun n hn => by
              change a + 1 + (n : ℤ) = a at hn
              omega)
        have hg : (K.resolutionLayerComponentShortComplex a q a).g = 0 :=
          hnext.eq_of_tgt _ _
        change K.resolutionLayerRetractionf a q a ≫
            ((K.X q).singleToResolutionStupidTrunc a).f a +
          (K.resolutionLayerComponentShortComplex a q a).g ≫ _ = 𝟙 _
        rw [hg, zero_comp, add_zero, HomologicalComplex.singleToResolutionStupidTrunc_f_self]
        simp only [resolutionLayerRetractionf, dif_pos rfl, Category.assoc,
          Iso.inv_hom_id_assoc]
        exact HomologicalComplex.stupidTruncSection_retraction _ _ _
      · have habove : a + 1 ≤ r := by omega
        have hzero : K.resolutionLayerRetractionf a q r = 0 := by
          simp only [resolutionLayerRetractionf, dif_neg hr]
        rw [hzero, zero_comp, zero_add]
        change ((K.X q).ιStupidTruncf (ComplexShape.embeddingUpIntGE a).op r ≫
            ((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE (a + 1)).op).f r) ≫
          ((K.X q).ιStupidTruncf (ComplexShape.embeddingUpIntGE (a + 1)).op r ≫
            ((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE a).op).f r) = 𝟙 _
        simp only [Category.assoc]
        rw [← Category.assoc
          (((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE (a + 1)).op).f r)
          ((K.X q).ιStupidTruncf (ComplexShape.embeddingUpIntGE (a + 1)).op r),
          HomologicalComplex.resolutionTruncProjectionSection _ _ _ habove,
          Category.id_comp]
        exact HomologicalComplex.stupidTruncSection_retraction _ _ _

/-- The actual single-layer-to-tail-to-next-tail sequence of totals. -/
def resolutionLayerTotalShortComplex [K.HasTotal (ComplexShape.down ℤ)] (a : ℤ) :
    ShortComplex (ChainComplex C ℤ) := by
  letI := K.hasTotal_resolutionSingleLayer a
  letI := K.hasTotal_resolutionTail a
  letI := K.hasTotal_resolutionTail (a + 1)
  exact totalShortComplexOfCompositeZero (ComplexShape.down ℤ)
    (K.resolutionSingleLayerToTail a) (K.resolutionTailMap a (a + 1) (by omega))
    (K.resolutionSingleLayerToTail_comp_nextCut a)

/-- The layer total is the actual kernel of the adjacent tail cut:
short exactness is derived from the component splittings and diagonal
coproduct universal properties. -/
theorem resolutionLayerTotalShortComplex_shortExact
    [K.HasTotal (ComplexShape.down ℤ)] (a : ℤ) :
    (K.resolutionLayerTotalShortComplex a).ShortExact := by
  letI := K.hasTotal_resolutionSingleLayer a
  letI := K.hasTotal_resolutionTail a
  letI := K.hasTotal_resolutionTail (a + 1)
  exact totalShortComplex_shortExact_of_componentSplitting (ComplexShape.down ℤ)
    (K.resolutionSingleLayerToTail a) (K.resolutionTailMap a (a + 1) (by omega))
    (K.resolutionSingleLayerToTail_comp_nextCut a) (K.resolutionLayerComponentSplitting a)

/-- The actual degreewise retraction of the layer's total inclusion. -/
def resolutionLayerTotalRetraction [K.HasTotal (ComplexShape.down ℤ)] (a n : ℤ) :
    letI := K.hasTotal_resolutionSingleLayer a
    letI := K.hasTotal_resolutionTail a
    ((K.resolutionTail a).total (ComplexShape.down ℤ)).X n ⟶
      ((K.resolutionSingleLayer a).total (ComplexShape.down ℤ)).X n := by
  letI := K.hasTotal_resolutionSingleLayer a
  letI := K.hasTotal_resolutionTail a
  letI := K.hasTotal_resolutionTail (a + 1)
  exact totalComponentRetraction (ComplexShape.down ℤ)
    (K.resolutionSingleLayerToTail a) (K.resolutionTailMap a (a + 1) (by omega))
    (K.resolutionSingleLayerToTail_comp_nextCut a) (K.resolutionLayerComponentSplitting a) n

/-- The actual degreewise section of the adjacent total cut. -/
def resolutionLayerTotalCutSection [K.HasTotal (ComplexShape.down ℤ)] (a n : ℤ) :
    letI := K.hasTotal_resolutionTail a
    letI := K.hasTotal_resolutionTail (a + 1)
    ((K.resolutionTail (a + 1)).total (ComplexShape.down ℤ)).X n ⟶
      ((K.resolutionTail a).total (ComplexShape.down ℤ)).X n := by
  letI := K.hasTotal_resolutionSingleLayer a
  letI := K.hasTotal_resolutionTail a
  letI := K.hasTotal_resolutionTail (a + 1)
  exact totalComponentSection (ComplexShape.down ℤ)
    (K.resolutionSingleLayerToTail a) (K.resolutionTailMap a (a + 1) (by omega))
    (K.resolutionSingleLayerToTail_comp_nextCut a) (K.resolutionLayerComponentSplitting a) n

/-- The retraction's coordinates are the actual component retractions. -/
@[reassoc]
theorem ιTotal_resolutionLayerTotalRetraction [K.HasTotal (ComplexShape.down ℤ)]
    (a q r n : ℤ) (h : q + r = n) :
    letI := K.hasTotal_resolutionSingleLayer a
    letI := K.hasTotal_resolutionTail a
    (K.resolutionTail a).ιTotal (ComplexShape.down ℤ) q r n h ≫
        K.resolutionLayerTotalRetraction a n =
      K.resolutionLayerRetractionf a q r ≫
        (K.resolutionSingleLayer a).ιTotal (ComplexShape.down ℤ) q r n h := by
  letI := K.hasTotal_resolutionSingleLayer a
  letI := K.hasTotal_resolutionTail a
  letI := K.hasTotal_resolutionTail (a + 1)
  exact ι_totalDesc _ _ _ _ _

/-- The section's coordinates retain the original truncation section
and projection, with the complete diagonal index equation. -/
@[reassoc]
theorem ιTotal_resolutionLayerTotalCutSection [K.HasTotal (ComplexShape.down ℤ)]
    (a q r n : ℤ) (h : q + r = n) :
    letI := K.hasTotal_resolutionTail a
    letI := K.hasTotal_resolutionTail (a + 1)
    (K.resolutionTail (a + 1)).ιTotal (ComplexShape.down ℤ) q r n h ≫
        K.resolutionLayerTotalCutSection a n =
      K.resolutionNextCutSectionf a q r ≫
        (K.resolutionTail a).ιTotal (ComplexShape.down ℤ) q r n h := by
  letI := K.hasTotal_resolutionSingleLayer a
  letI := K.hasTotal_resolutionTail a
  letI := K.hasTotal_resolutionTail (a + 1)
  exact ι_totalDesc _ _ _ _ _

end HomologicalComplex₂
