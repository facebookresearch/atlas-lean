/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailMap
public import MathlibExt.Algebra.Homology.SpectralObjectNativeSpectralSequenceMap

/-!
# The same native product-tail spectral sequence maps in its bicomplex

The actual product-tail spectral-object morphism induces the native page
chain maps and successor-homology squares. On the first page, its original
interval comparison identifies the component with homology of the actual
quotient-complex map. This compares morphisms in the same sequence; no
alternative sequence or convergence outcome is selected.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  {K L : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)]

/-- The actual native page and successor maps, with their contravariant
opposite-bicomplex direction. -/
def dualResolutionTailSpectralSequenceHom (φ : K ⟶ L) :
    L.dualResolutionTailSpectralSequence ⟶ K.dualResolutionTailSpectralSequence :=
  CategoryTheory.Abelian.SpectralObject.Hom.nativeSpectralSequenceMap
    coreE₁DecreasingCohomological (dualResolutionTailSpectralObjectMap φ)

/-- The original first-page interval chart retains the actual quotient
cochain map, in every original integer bidegree. -/
@[reassoc]
theorem dualResolutionTailSpectralSequenceHom_firstInterval
    (φ : K ⟶ L) (p q : ℤ) :
    ((dualResolutionTailSpectralSequenceHom φ).hom 1 le_rfl).f (p, q) ≫
        (K.dualResolutionTailSpectralSequenceE1IntervalIso p q).hom =
      (L.dualResolutionTailSpectralSequenceE1IntervalIso p q).hom ≫
        HomologicalComplex.homologyMap
          ((CategoryTheory.Abelian.SpectralObject.intervalQuotientDiagramMap
            (dualResolutionTailEIntHom φ)).app
              (mk₁ (homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))))
          (p + q) := by
  simpa only [dualResolutionTailSpectralSequenceHom,
    dualResolutionTailSpectralSequenceE1IntervalIso,
    dualResolutionTailSpectralObjectMap_hom_app] using
      CategoryTheory.Abelian.SpectralObject.Hom.nativeSpectralSequenceMap_firstPage
        coreE₁DecreasingCohomological (dualResolutionTailSpectralObjectMap φ)
        (p, q) ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl

@[simp]
theorem dualResolutionTailSpectralSequenceHom_id :
    dualResolutionTailSpectralSequenceHom (𝟙 K) = 𝟙 _ := by
  unfold dualResolutionTailSpectralSequenceHom
  rw [dualResolutionTailSpectralObjectMap_id,
    CategoryTheory.Abelian.SpectralObject.Hom.nativeSpectralSequenceMap_id]

variable {M : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)} [M.HasTotal (.down ℤ)]

@[reassoc (attr := simp)]
theorem dualResolutionTailSpectralSequenceHom_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    dualResolutionTailSpectralSequenceHom (φ ≫ ψ) =
      dualResolutionTailSpectralSequenceHom ψ ≫ dualResolutionTailSpectralSequenceHom φ := by
  unfold dualResolutionTailSpectralSequenceHom
  rw [dualResolutionTailSpectralObjectMap_comp,
    CategoryTheory.Abelian.SpectralObject.Hom.nativeSpectralSequenceMap_comp]

end HomologicalComplex₂
