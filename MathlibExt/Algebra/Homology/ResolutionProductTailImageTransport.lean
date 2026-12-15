/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailImageEndpoints
public import MathlibExt.Algebra.Homology.ResolutionProductTailDecreasingDiagram

/-!
# Original finite tail-image coefficient maps and canonical lowest-grade transport

A morphism of the actual tail-to-total diagrams induces native image maps
on original tail homology. Their inclusion characteristics give the
adjacent-step square and native cokernel maps on the original grades.
These maps retain identities and compositions. At a common actual lower
support bound, the canonical lowest grade-to-total edge commutes with the
same total-homology map. No spectral-page chart is supplied or redefined.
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

include ht in
/-- The actual cochain inclusion square maps to the ORIGINAL homology inclusion square. -/
theorem originalTailHomologyCoefficient_square (p n : ℤ) :
    homologyMap (τ.app (op p)) n ≫ toTotal N p n =
      toTotal M p n ≫ homologyMap t n := by
  change homologyMap (τ.app (op p)) n ≫ homologyMap (N.dualResolutionTailInclusion p) n =
    homologyMap (M.dualResolutionTailInclusion p) n ≫ homologyMap t n
  rw [← homologyMap_comp, ← homologyMap_comp, ht]

/-- Use the native image map of the EARNED original homology square. -/
def originalTailImageCoefficient (p n : ℤ) : imagePiece M p n ⟶ imagePiece N p n :=
  image.map (Arrow.homMk' (homologyMap (τ.app (op p)) n) (homologyMap t n)
    (originalTailHomologyCoefficient_square M N τ t ht p n))

/-- The image map retains the original inclusion into SAME total homology. -/
@[reassoc]
theorem originalTailImageCoefficient_ι (p n : ℤ) :
    originalTailImageCoefficient M N τ t ht p n ≫ image.ι (toTotal N p n) =
      image.ι (toTotal M p n) ≫ homologyMap t n :=
  image.map_ι _

/-- Its cover retains the actual original tail-homology coefficient map. -/
@[reassoc]
theorem originalTailImageCoefficient_cover (p n : ℤ) :
    factorThruImage (toTotal M p n) ≫ originalTailImageCoefficient M N τ t ht p n =
      homologyMap (τ.app (op p)) n ≫ factorThruImage (toTotal N p n) :=
  image.factor_map _

/-- Adjacent ORIGINAL image steps commute with the actual coefficient maps. -/
@[reassoc]
theorem originalTailImageCoefficient_step (p n : ℤ) :
    imageStep M p n ≫ originalTailImageCoefficient M N τ t ht p n =
      originalTailImageCoefficient M N τ t ht (p + 1) n ≫ imageStep N p n := by
  apply (cancel_mono (image.ι (toTotal N p n))).1
  simp only [Category.assoc, originalTailImageCoefficient_ι, imageStep_ι_assoc,
    imageStep_ι]

/-- The actual step square gives the native coefficient map on original grade cokernels. -/
def originalTailGradeCoefficient (p n : ℤ) : grade M p n ⟶ grade N p n :=
  cokernel.map (imageStep M p n) (imageStep N p n)
    (originalTailImageCoefficient M N τ t ht (p + 1) n)
    (originalTailImageCoefficient M N τ t ht p n)
    (originalTailImageCoefficient_step M N τ t ht p n)

/-- The native grade map keeps the ORIGINAL image quotient projection. -/
@[reassoc]
theorem originalTailGradeCoefficient_π (p n : ℤ) :
    cokernel.π (imageStep M p n) ≫ originalTailGradeCoefficient M N τ t ht p n =
      originalTailImageCoefficient M N τ t ht p n ≫ cokernel.π (imageStep N p n) := by
  dsimp only [originalTailGradeCoefficient, cokernel.map]
  exact cokernel.π_desc _ _ _

/-- Identity coefficients preserve every original image piece. -/
theorem originalTailImageCoefficient_id (p n : ℤ) :
    originalTailImageCoefficient M M (𝟙 _) (𝟙 _) (by intro p; simp) p n = 𝟙 _ := by
  apply (cancel_mono (image.ι (toTotal M p n))).1
  simp only [originalTailImageCoefficient_ι, homologyMap_id, Category.comp_id, Category.id_comp]

/-- Identity coefficients preserve every ORIGINAL grade quotient. -/
theorem originalTailGradeCoefficient_id (p n : ℤ) :
    originalTailGradeCoefficient M M (𝟙 _) (𝟙 _) (by intro p; simp) p n = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (imageStep M p n))).1
  simp only [originalTailGradeCoefficient_π, originalTailImageCoefficient_id,
    Category.id_comp, Category.comp_id]

section Composition

variable (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [P.HasTotal (.down ℤ)]
    (σ : N.dualResolutionTailDecreasingFunctor ⟶ P.dualResolutionTailDecreasingFunctor)
    (s : N.dualResolutionTotal ⟶ P.dualResolutionTotal)
    (hs : ∀ p : ℤ, σ.app (op p) ≫ P.dualResolutionTailInclusion p =
      N.dualResolutionTailInclusion p ≫ s)

include ht hs in
/-- Composition preserves the actual tail-to-total square. -/
theorem originalTailCoefficient_comp_square (p : ℤ) :
    (τ ≫ σ).app (op p) ≫ P.dualResolutionTailInclusion p =
      M.dualResolutionTailInclusion p ≫ (t ≫ s) := by
  rw [NatTrans.comp_app, Category.assoc, hs, ← Category.assoc, ht, Category.assoc]

/-- Native original-image coefficient maps retain composition. -/
@[reassoc]
theorem originalTailImageCoefficient_comp (p n : ℤ) :
    originalTailImageCoefficient M N τ t ht p n ≫ originalTailImageCoefficient N P σ s hs p n =
      originalTailImageCoefficient M P (τ ≫ σ) (t ≫ s)
        (originalTailCoefficient_comp_square M N τ t ht P σ s hs) p n := by
  apply (cancel_mono (image.ι (toTotal P p n))).1
  simp only [Category.assoc, originalTailImageCoefficient_ι_assoc,
    originalTailImageCoefficient_ι, homologyMap_comp]

/-- Original grade coefficients retain the SAME composition through quotient projections. -/
theorem originalTailGradeCoefficient_comp (p n : ℤ) :
    originalTailGradeCoefficient M N τ t ht p n ≫ originalTailGradeCoefficient N P σ s hs p n =
      originalTailGradeCoefficient M P (τ ≫ σ) (t ≫ s)
        (originalTailCoefficient_comp_square M N τ t ht P σ s hs) p n := by
  apply (cancel_epi (cokernel.π (imageStep M p n))).1
  simp only [Category.assoc, originalTailGradeCoefficient_π_assoc,
    originalTailGradeCoefficient_π, originalTailImageCoefficient_comp_assoc,
    originalTailImageCoefficient_comp]

end Composition

section LowestEdge

variable [HasCountableProducts C] [LocallySmall.{v} C] [WellPowered.{v} C]
    [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
    (hM : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))
    (hN : ∀ i r : ℤ, r < 0 → IsZero ((N.X i).X r))
    (b : ℤ) (belowM : ∀ i r : ℤ, i < b → IsZero ((M.X i).X r))
    (belowN : ∀ i r : ℤ, i < b → IsZero ((N.X i).X r))

/-- The canonical lowest ORIGINAL grade edge is natural for the actual total coefficient map. -/
theorem originalTailLowestGradeIso_coefficient :
    originalTailGradeCoefficient M N τ t ht 0 b ≫ (originalTailLowestGradeIso N hN b belowN).hom =
      (originalTailLowestGradeIso M hM b belowM).hom ≫ homologyMap t b := by
  apply (cancel_epi (cokernel.π (imageStep M 0 b))).1
  simp only [Category.assoc, originalTailGradeCoefficient_π_assoc,
    originalTailLowestGradeIso_π_assoc, originalTailLowestGradeIso_π,
    originalTailImageCoefficient_ι]

end LowestEdge

end HomologicalComplex₂
