/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailFilteredObject

/-!
# Native filtered transport of original tail-image coefficients

The earned tail-to-total coefficient square gives a native morphism of
the original filtered objects. Its existing native graded-piece map agrees
with the original image-step cokernel coefficient after the canonical
grade comparison. Identities, composition and the lowest supported edge
retain the original total-homology coefficient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open HomologicalComplex₂.ResolutionProductTailCommonBoundary

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M N : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
    [M.HasTotal (.down ℤ)] [N.HasTotal (.down ℤ)]
    (τ : M.dualResolutionTailDecreasingFunctor ⟶ N.dualResolutionTailDecreasingFunctor)
    (t : M.dualResolutionTotal ⟶ N.dualResolutionTotal)
    (ht : ∀ p : ℤ, τ.app (op p) ≫ N.dualResolutionTailInclusion p =
      M.dualResolutionTailInclusion p ≫ t)

/-- The actual inclusion square earns a native morphism of original filtered objects. -/
def originalTailFilteredCoefficient (n : ℤ) :
    originalTailHomologyFilteredObject M n ⟶ originalTailHomologyFilteredObject N n :=
  FilteredObject.homMk (homologyMap t n)
    (fun i ↦ originalTailImageCoefficient M N τ t ht i.unop n)
    (fun i ↦ originalTailImageCoefficient_ι M N τ t ht i.unop n)

/-- Its underlying map is the the same original total-homology coefficient. -/
theorem originalTailFilteredCoefficient_hom (n : ℤ) :
    (originalTailFilteredCoefficient M N τ t ht n).hom = homologyMap t n := rfl

/-- Native level coefficients are exactly the original image coefficients. -/
theorem originalTailFilteredCoefficient_app (p n : ℤ) :
    (originalTailFilteredCoefficient M N τ t ht n).natTrans.app (op p) =
      originalTailImageCoefficient M N τ t ht p n := rfl

/-- Native and original grade coefficients commute with the earned comparison. -/
@[reassoc]
theorem originalTailFilteredGradeIso_coefficient (p n : ℤ) :
    FilteredObject.gradedPieceMap (originalTailFiltrationStep p)
        (originalTailFilteredCoefficient M N τ t ht n) ≫
      (originalTailFilteredGradeIso N p n).hom =
        (originalTailFilteredGradeIso M p n).hom ≫
          originalTailGradeCoefficient M N τ t ht p n := by
  apply (cancel_epi (cokernel.π
    ((originalTailHomologyFilteredObject M n).filtration.diagram.map
      (originalTailFiltrationStep p)))).1
  simp only [Category.assoc, FilteredObject.gradedPieceMap_π_assoc,
    originalTailFilteredGradeIso_π_assoc, originalTailFilteredGradeIso_π,
    originalTailGradeCoefficient_π, originalTailFilteredCoefficient_app]

/-- The identity original coefficient is the identity native filtered morphism. -/
theorem originalTailFilteredCoefficient_id (n : ℤ) :
    originalTailFilteredCoefficient M M (𝟙 _) (𝟙 _) (by intro p; simp) n =
      𝟙 (originalTailHomologyFilteredObject M n) := by
  apply FilteredObject.hom_ext
  change homologyMap (𝟙 M.dualResolutionTotal) n = 𝟙 _
  rw [homologyMap_id]

section Composition

variable (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [P.HasTotal (.down ℤ)]
    (σ : N.dualResolutionTailDecreasingFunctor ⟶ P.dualResolutionTailDecreasingFunctor)
    (s : N.dualResolutionTotal ⟶ P.dualResolutionTotal)
    (hs : ∀ p : ℤ, σ.app (op p) ≫ P.dualResolutionTailInclusion p =
      N.dualResolutionTailInclusion p ≫ s)

/-- Native filtered composition preserves the actual composite coefficient square. -/
theorem originalTailFilteredCoefficient_comp (n : ℤ) :
    originalTailFilteredCoefficient M N τ t ht n ≫ originalTailFilteredCoefficient N P σ s hs n =
      originalTailFilteredCoefficient M P (τ ≫ σ) (t ≫ s)
        (originalTailCoefficient_comp_square M N τ t ht P σ s hs) n := by
  apply FilteredObject.hom_ext
  change homologyMap t n ≫ homologyMap s n = homologyMap (t ≫ s) n
  rw [homologyMap_comp]

end Composition

section LowestEdge

variable [HasCountableProducts C] [LocallySmall.{v} C] [WellPowered.{v} C]
    [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
    (hM : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))
    (hN : ∀ i r : ℤ, r < 0 → IsZero ((N.X i).X r))
    (b : ℤ) (belowM : ∀ i r : ℤ, i < b → IsZero ((M.X i).X r))
    (belowN : ∀ i r : ℤ, i < b → IsZero ((N.X i).X r))

/-- The canonical lowest native grade reads the same original total homology. -/
def originalTailFilteredLowestEdgeIso :
    FilteredObject.gradedPiece (originalTailFiltrationStep 0)
        (originalTailHomologyFilteredObject M b) ≅ M.dualResolutionTotal.homology b :=
  originalTailFilteredGradeIso M 0 b ≪≫ originalTailLowestGradeIso M hM b belowM

/-- The original coefficient acts naturally on the lowest native grade-to-total edge. -/
theorem originalTailFilteredLowestEdgeIso_coefficient :
    FilteredObject.gradedPieceMap (originalTailFiltrationStep 0)
        (originalTailFilteredCoefficient M N τ t ht b) ≫
      (originalTailFilteredLowestEdgeIso N hN b belowN).hom =
        (originalTailFilteredLowestEdgeIso M hM b belowM).hom ≫ homologyMap t b := by
  simp only [originalTailFilteredLowestEdgeIso, Iso.trans_hom, Category.assoc]
  rw [originalTailFilteredGradeIso_coefficient_assoc, originalTailLowestGradeIso_coefficient]

end LowestEdge

end HomologicalComplex₂
