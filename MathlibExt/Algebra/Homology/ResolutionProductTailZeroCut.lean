/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ResolutionProductTail

/-!
# The actual zero cut of a nonnegative resolution bicomplex

If the original resolution cells below zero vanish, the native projection
to its zero tail is an isomorphism componentwise. Its chosen total map is
therefore an isomorphism, and dualizing gives the actual zero-tail
inclusion into the original chosen product total. The total is not
replaced by a supplied product model, and no bound on the other coordinate
or cohomology is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace HomologicalComplex₂

section Projection

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (K : HomologicalComplex₂ C (.down ℤ) (.down ℤ))

/-- Native zero-tail projection is invertible under the original
nonnegative resolution support condition. -/
theorem resolutionTailProjection_zero_isIso_of_nonnegative
    (hK : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r)) :
    IsIso (K.resolutionTailProjection 0) := by
  letI : (ComplexShape.embeddingUpIntGE 0).IsRelIff :=
    ComplexShape.instIsRelIffNatIntEmbeddingUpIntGE 0
  letI : (ComplexShape.embeddingUpIntGE 0).IsTruncGE :=
    ComplexShape.instIsTruncGENatIntEmbeddingUpIntGE 0
  letI : (ComplexShape.embeddingUpIntGE 0).op.IsRelIff :=
    ComplexShape.Embedding.instIsRelIffOp (e := ComplexShape.embeddingUpIntGE 0)
  letI : (ComplexShape.embeddingUpIntGE 0).op.IsTruncLE :=
    ComplexShape.Embedding.instIsTruncLEOpOfIsTruncGE (e := ComplexShape.embeddingUpIntGE 0)
  letI (q r : ℤ) : IsIso (((K.resolutionTailProjection 0).f q).f r) := by
    change IsIso (((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE 0).op).f r)
    by_cases hr : 0 ≤ r
    · exact (K.X q).isIso_πStupidTrunc_f (ComplexShape.embeddingUpIntGE 0).op
        (show (ComplexShape.embeddingUpIntGE 0).op.f r.toNat = r by
          change 0 + (r.toNat : ℤ) = r
          omega)
    · apply IsZero.isIso
      · exact hK q r (by omega)
      · exact (K.X q).isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE 0).op r (by
          intro n hn
          change 0 + (n : ℤ) = r at hn
          omega)
  letI (q : ℤ) : IsIso ((K.resolutionTailProjection 0).f q) :=
    HomologicalComplex.Hom.isIso_of_components _
  exact HomologicalComplex.Hom.isIso_of_components _

variable [K.HasTotal (.down ℤ)]

/-- The actual total of the native zero projection is invertible, by
the original total-map composition laws and the derived tail total. -/
def totalResolutionTailProjectionZeroIso
    (hK : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r)) :
    letI := K.hasTotal_resolutionTail 0
    K.total (.down ℤ) ≅ (K.resolutionTail 0).total (.down ℤ) := by
  letI := K.hasTotal_resolutionTail 0
  letI := K.resolutionTailProjection_zero_isIso_of_nonnegative hK
  let e := asIso (K.resolutionTailProjection 0)
  exact
    { hom := total.map e.hom (.down ℤ)
      inv := total.map e.inv (.down ℤ)
      hom_inv_id := by rw [← total.map_comp, e.hom_inv_id, total.map_id]
      inv_hom_id := by rw [← total.map_comp, e.inv_hom_id, total.map_id] }

end Projection

section DualTotal

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ))
  [K.HasTotal (.down ℤ)]

/-- The actual zero-tail product complex is the original chosen
product total when the original resolution direction is nonnegative. -/
def dualResolutionTailZeroIso
    (hK : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r)) :
    K.dualResolutionTail 0 ≅ K.dualResolutionTotal := by
  letI := K.hasTotal_resolutionTail 0
  exact (HomologicalComplex.unopFunctor D (.down ℤ)).mapIso
    (K.totalResolutionTailProjectionZeroIso hK).op

/-- The forward comparison is exactly the original zero-tail inclusion. -/
@[simp]
theorem dualResolutionTailZeroIso_hom
    (hK : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r)) :
    (K.dualResolutionTailZeroIso hK).hom = K.dualResolutionTailInclusion 0 := rfl

end DualTotal

end HomologicalComplex₂
