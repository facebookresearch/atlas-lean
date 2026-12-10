/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailHomologyFiltration
public import MathlibExt.Algebra.Homology.SpectralObject.EndpointStabilization
public import MathlibExt.Algebra.Homology.TotalComplexSymmetryDownInt

/-!
# Finite endpoints of the actual bounded product-tail filtration

An original termwise lower bound makes the horizontal tail inclusion
invertible below that bound. Nonnegative support in the other direction
makes each tail degree above the total degree zero. These facts earn the
omitted-interval vanishings and the finite-page/actual-image-graded comparison.
All products here are the original chosen totals and their actual tails.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

/-- An actual lower termwise support bound makes the original tail inclusion invertible. -/
theorem dualResolutionTailInclusion_isIso_of_inner_bound (b : ℤ)
    (hz : ∀ q r : ℤ, r < b → IsZero ((K.X q).X r))
    (p : ℤ) (hp : p ≤ b) : IsIso (K.dualResolutionTailInclusion p) := by
  letI := K.hasTotal_resolutionTail p
  letI (q : ℤ) : IsIso ((K.resolutionTailProjection p).f q) := by
    letI : (K.X q).IsStrictlySupported (ComplexShape.embeddingUpIntGE p).op :=
      { isZero := fun r hr => hz q r (by
          by_contra h
          apply hr (r - p).toNat
          change p + ((r - p).toNat : ℤ) = r
          omega) }
    change IsIso ((K.X q).πStupidTrunc (ComplexShape.embeddingUpIntGE p).op)
    infer_instance
  letI : IsIso (K.resolutionTailProjection p) := by
    apply HomologicalComplex.Hom.isIso_of_components
  let e := total.mapIso (asIso (K.resolutionTailProjection p)) (.down ℤ)
  letI : IsIso (total.map (K.resolutionTailProjection p) (.down ℤ)) := by
    change IsIso e.hom
    infer_instance
  change IsIso ((total.map (K.resolutionTailProjection p) (.down ℤ)).unop)
  infer_instance

/-- The actual degreewise tail object is zero beyond the total degree. -/
theorem dualResolutionTail_degree_isZero_of_outer_nonnegative
    (hz : ∀ q r : ℤ, q < 0 → IsZero ((K.X q).X r))
    (p n : ℤ) (hn : n < p) : IsZero ((K.dualResolutionTail p).X n) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply K.dualResolutionTailDegree_hom_ext p n
  intro q r h
  simp only [Category.id_comp, zero_comp]
  by_cases hq : q < 0
  · exact (hz q r hq).unop.eq_of_tgt _ _
  · exact K.dualResolutionTailDegreeProjection_eq_zero p q r n h (by omega)

theorem dualResolutionTail_homology_isZero_of_outer_nonnegative
    (hz : ∀ q r : ℤ, q < 0 → IsZero ((K.X q).X r))
    (p n : ℤ) (hn : n < p) : IsZero ((K.dualResolutionTail p).homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ ((K.dualResolutionTail p).sc n)
    (K.dualResolutionTail_degree_isZero_of_outer_nonnegative hz p n hn)

/-- The actual image inclusion is invertible below the original termwise bound. -/
theorem dualResolutionTailHomologyImage_arrow_isIso_of_inner_bound (b : ℤ)
    (hz : ∀ q r : ℤ, r < b → IsZero ((K.X q).X r))
    (p n : ℤ) (hp : p ≤ b) : IsIso (K.dualResolutionTailHomologyImage p n).arrow := by
  letI : IsIso (K.dualResolutionTailInclusion p) :=
    K.dualResolutionTailInclusion_isIso_of_inner_bound b hz p hp
  let f := HomologicalComplex.homologyMap (K.dualResolutionTailInclusion p) n
  letI : IsIso f := inferInstance
  letI : Epi (image.ι f) := epi_image_of_epi f
  letI : IsIso (image.ι f) := isIso_of_mono_of_epi _
  change IsIso (Subobject.mk (image.ι f)).arrow
  rw [← Subobject.underlyingIso_arrow (image.ι f)]
  infer_instance

/-- The actual image piece is zero above its total degree. -/
theorem dualResolutionTailHomologyImage_isZero_of_outer_nonnegative
    (hz : ∀ q r : ℤ, q < 0 → IsZero ((K.X q).X r))
    (p n : ℤ) (hn : n < p) : IsZero (K.dualResolutionTailHomologyImage p n : D) := by
  let f := HomologicalComplex.homologyMap (K.dualResolutionTailInclusion p) n
  have hf : f = 0 :=
    (K.dualResolutionTail_homology_isZero_of_outer_nonnegative hz p n hn).eq_of_src _ _
  letI : Epi (factorThruImage f) := inferInstance
  have hι : image.ι f = 0 := by
    apply (cancel_epi (factorThruImage f)).1
    simpa only [comp_zero] using (image.fac f).trans hf
  have harrow : (K.dualResolutionTailHomologyImage p n).arrow = 0 := by
    change (Subobject.mk (image.ι f)).arrow = 0
    rw [← Subobject.underlyingIso_arrow (image.ι f), hι, comp_zero]
  apply (IsZero.iff_id_eq_zero _).2
  apply (cancel_mono (K.dualResolutionTailHomologyImage p n).arrow).1
  simp only [harrow, comp_zero, zero_comp]

/-- The actual finite-to-top remainder vanishes when the tail is the whole total. -/
theorem dualResolutionTail_upperInterval_isZero_of_inner_bound (b : ℤ)
    (hz : ∀ q r : ℤ, r < b → IsZero ((K.X q).X r))
    (a n : ℤ) (ha : a ≤ b) :
    IsZero ((K.dualResolutionTailSpectralObject.H n).obj
      (mk₁ (homOfLE (show ((-a : ℤ) : EInt) ≤ ⊤ from le_top)))) := by
  letI : IsIso (K.dualResolutionTailEIntFunctor.map
      (homOfLE (show ((-a : ℤ) : EInt) ≤ ⊤ from le_top))) := by
    change IsIso (K.dualResolutionTailInclusion (-(-a)))
    simpa only [neg_neg] using K.dualResolutionTailInclusion_isIso_of_inner_bound b hz a ha
  change IsZero ((cokernel (K.dualResolutionTailEIntFunctor.map
    (homOfLE (show ((-a : ℤ) : EInt) ≤ ⊤ from le_top)))).homology n)
  exact (HomologicalComplex.homologyFunctor D (.up ℤ) n).map_isZero
    (isZero_cokernel_of_epi _)

/-- The actual finite native page, with the original four interval cuts retained. -/
def dualResolutionTailFinitePageIntervalIso (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page r hr).X (p, q) ≅
      K.dualResolutionTailSpectralObject.E
        (homOfLE (show ((-(p + r) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp; omega))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
        (homOfLE (show ((-p : ℤ) : EInt) ≤ ((-(p - r + 1) : ℤ) : EInt) by simp; omega))
        (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) :=
  K.dualResolutionTailSpectralObject.spectralSequencePageXIso coreE₁DecreasingCohomological
    r hr (p, q)
    ((-(p + r) : ℤ) : EInt) ((-(p + 1) : ℤ) : EInt)
    ((-p : ℤ) : EInt) ((-(p - r + 1) : ℤ) : EInt)
    (by change ((-(p + r) : ℤ) : EInt) = ((-p - r : ℤ) : EInt); congr 1; omega)
    (by change ((-(p + 1) : ℤ) : EInt) = ((-p - 1 : ℤ) : EInt); congr 1; omega)
    rfl
    (by change ((-(p - r + 1) : ℤ) : EInt) = ((-p + r - 1 : ℤ) : EInt); congr 1; omega)
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) (by omega)

/-- Earned endpoint vanishings identify the same native page with the
actual image-filtration graded object of the original product total. -/
def dualResolutionTailFinitePageGradedIso (b : ℤ)
    (hinner : ∀ q r : ℤ, r < b → IsZero ((K.X q).X r))
    (houter : ∀ q r : ℤ, q < 0 → IsZero ((K.X q).X r))
    (r : ℤ) (hr : 1 ≤ r) (p q : ℤ)
    (hleft : q + 1 < r) (hright : p - r + 1 ≤ b) :
    ((K.dualResolutionTailSpectralSequence).page r hr).X (p, q) ≅
      K.dualResolutionTailHomologyGraded p (p + q) :=
  K.dualResolutionTailFinitePageIntervalIso r hr p q ≪≫
    K.dualResolutionTailSpectralObject.finiteIntervalPaddingIso (p + q)
      (show ((-(p + r) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp; omega)
      (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)
      (show ((-p : ℤ) : EInt) ≤ ((-(p - r + 1) : ℤ) : EInt) by simp; omega)
      ((K.dualResolutionTail_homology_isZero_of_outer_nonnegative houter
        (p + r) (p + q + 1) (by omega)).of_iso
          (K.dualResolutionTailBottomIntervalHomologyIso (p + r) (p + q + 1)))
      (K.dualResolutionTail_upperInterval_isZero_of_inner_bound b hinner
        (p - r + 1) (p + q - 1) hright) ≪≫
    K.dualResolutionFullIntervalTailHomologyGradedIso p (p + q)

end HomologicalComplex₂
