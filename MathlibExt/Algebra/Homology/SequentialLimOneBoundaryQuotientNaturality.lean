/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.BoundaryQuotientSequence
public import MathlibExt.Algebra.Homology.SequentialLimOneRestrictionObstruction

/-!
# Boundary-quotient maps for sequential lim¹ restrictions

A commuting square of inverse towers induces the native map between
the kernels of their lim¹ restriction maps. For rows ending in those
kernels, an ambient lim¹ square determines the third row square by
kernel monicity. The row and boundary maps then induce a map of
boundary-quotient sequences.

For short exact rows, the last maps identify their cokernels with the
restriction kernels. These identifications are natural in the tower
square, as are the two boundary-quotient projections.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits.SequentialLimOneRestriction

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- A commuting tower square gives the native map of the lim¹ restriction kernels. -/
def restrictionKernelMap
    {F G F' G' : ℕᵒᵖ ⥤ C} (η : F ⟶ G) (η' : F' ⟶ G')
    (α : F ⟶ F') (β : G ⟶ G') (h : η ≫ β = α ≫ η') :
    kernel (sequentialLimOneMap η) ⟶ kernel (sequentialLimOneMap η') :=
  kernel.map (sequentialLimOneMap η) (sequentialLimOneMap η')
    (sequentialLimOneMap α) (sequentialLimOneMap β) (by
      simpa only [sequentialLimOneMap_comp] using
        congrArg (fun θ : F ⟶ G' => sequentialLimOneMap θ) h)

/-- The map preserves the original kernel inclusions and lim¹ map of the left side of the square. -/
@[simp, reassoc]
theorem restrictionKernelMap_ι
    {F G F' G' : ℕᵒᵖ ⥤ C} (η : F ⟶ G) (η' : F' ⟶ G')
    (α : F ⟶ F') (β : G ⟶ G') (h : η ≫ β = α ≫ η') :
    restrictionKernelMap η η' α β h ≫ kernel.ι (sequentialLimOneMap η') =
      kernel.ι (sequentialLimOneMap η) ≫ sequentialLimOneMap α := by
  simp only [restrictionKernelMap, kernel.map, kernel.lift_ι]

/-- The identity tower square gives the identity obstruction map. -/
@[simp]
theorem restrictionKernelMap_id {F G : ℕᵒᵖ ⥤ C} (η : F ⟶ G) :
    restrictionKernelMap η η (𝟙 F) (𝟙 G) (by simp) =
      𝟙 (kernel (sequentialLimOneMap η)) := by
  apply (cancel_mono (kernel.ι (sequentialLimOneMap η))).1
  simp only [restrictionKernelMap_ι, sequentialLimOneMap_id,
    Category.comp_id, Category.id_comp]

/-- Pasting the original tower squares pastes their obstruction maps. -/
theorem restrictionKernelMap_comp
    {F G F' G' F'' G'' : ℕᵒᵖ ⥤ C}
    (η : F ⟶ G) (η' : F' ⟶ G') (η'' : F'' ⟶ G'')
    (α : F ⟶ F') (β : G ⟶ G') (α' : F' ⟶ F'') (β' : G' ⟶ G'')
    (h : η ≫ β = α ≫ η') (h' : η' ≫ β' = α' ≫ η'') :
    restrictionKernelMap η η'' (α ≫ α') (β ≫ β')
        (by rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc]) =
      restrictionKernelMap η η' α β h ≫ restrictionKernelMap η' η'' α' β' h' := by
  apply (cancel_mono (kernel.ι (sequentialLimOneMap η''))).1
  simp only [Category.assoc, restrictionKernelMap_ι, restrictionKernelMap_ι_assoc,
    sequentialLimOneMap_comp]

section Rows

variable {F G F' G' : ℕᵒᵖ ⥤ C} (η : F ⟶ G) (η' : F' ⟶ G')
  (α : F ⟶ F') (β : G ⟶ G') (hη : η ≫ β = α ≫ η')
  {U V U' V' : C} (u : U ⟶ V) (v : V ⟶ kernel (sequentialLimOneMap η))
  (w : u ≫ v = 0) (u' : U' ⟶ V') (v' : V' ⟶ kernel (sequentialLimOneMap η'))
  (w' : u' ≫ v' = 0) (aU : U ⟶ U') (aV : V ⟶ V')
  (h₁₂ : aU ≫ u' = u ≫ aV)
  (h₂₃ : aV ≫ v' ≫ kernel.ι (sequentialLimOneMap η') =
    v ≫ kernel.ι (sequentialLimOneMap η) ≫ sequentialLimOneMap α)

/-- The ambient lim¹ square earns the row map with the native obstruction component. -/
def restrictionRowMap :
    ShortComplex.mk u v w ⟶ ShortComplex.mk u' v' w' where
  τ₁ := aU
  τ₂ := aV
  τ₃ := restrictionKernelMap η η' α β hη
  comm₁₂ := h₁₂
  comm₂₃ := by
    apply (cancel_mono (kernel.ι (sequentialLimOneMap η'))).1
    simpa only [Category.assoc, restrictionKernelMap_ι] using h₂₃

/-- The obstruction component is the native map on the given lim¹ kernels. -/
theorem restrictionRowMap_τ₃ :
    (restrictionRowMap η η' α β hη u v w u' v' w' aU aV h₁₂ h₂₃).τ₃ =
      restrictionKernelMap η η' α β hη := rfl

/-- The boundary maps and the earned row map induce the actual map of boundary-quotient sequences. -/
def boundaryQuotientRestrictionMap {B B' : C}
    (a : B ⟶ U) (a' : B' ⟶ U') (b : B ⟶ B') (ha : a ≫ aU = b ≫ a') :
    ShortComplex.boundaryQuotientSequence (ShortComplex.mk u v w) a ⟶
      ShortComplex.boundaryQuotientSequence (ShortComplex.mk u' v' w') a' :=
  ShortComplex.boundaryQuotientSequenceMap
    (restrictionRowMap η η' α β hη u v w u' v' w' aU aV h₁₂ h₂₃) a a' b ha

/-- The first quotient projection retains the original first-row map. -/
@[reassoc]
theorem boundaryQuotientRestrictionMap_π_τ₁ {B B' : C}
    (a : B ⟶ U) (a' : B' ⟶ U') (b : B ⟶ B') (ha : a ≫ aU = b ≫ a') :
    cokernel.π a ≫
        (boundaryQuotientRestrictionMap η η' α β hη u v w u' v' w' aU aV h₁₂ h₂₃
          a a' b ha).τ₁ = aU ≫ cokernel.π a' :=
  ShortComplex.boundaryQuotientSequenceMap_π_τ₁ _ a a' b ha

/-- The middle quotient projection retains the original middle-row map. -/
@[reassoc]
theorem boundaryQuotientRestrictionMap_π_τ₂ {B B' : C}
    (a : B ⟶ U) (a' : B' ⟶ U') (b : B ⟶ B') (ha : a ≫ aU = b ≫ a') :
    cokernel.π (a ≫ u) ≫
        (boundaryQuotientRestrictionMap η η' α β hη u v w u' v' w' aU aV h₁₂ h₂₃
          a a' b ha).τ₂ = aV ≫ cokernel.π (a' ≫ u') :=
  ShortComplex.boundaryQuotientSequenceMap_π_τ₂ _ a a' b ha

/-- Passing to boundary quotients retains the actual obstruction map. -/
theorem boundaryQuotientRestrictionMap_τ₃ {B B' : C}
    (a : B ⟶ U) (a' : B' ⟶ U') (b : B ⟶ B') (ha : a ≫ aU = b ≫ a') :
    (boundaryQuotientRestrictionMap η η' α β hη u v w u' v' w' aU aV h₁₂ h₂₃
      a a' b ha).τ₃ = restrictionKernelMap η η' α β hη := rfl

include h₂₃ in
/-- The cokernel chart earned from each original short exact row is natural in the tower square. -/
@[reassoc]
theorem cokernelKernelIso_naturality
    (hS : (ShortComplex.mk u v w).ShortExact)
    (hT : (ShortComplex.mk u' v' w').ShortExact) :
    cokernel.map u u' aU aV h₁₂.symm ≫ (cokernelKernelIso η' u' v' w' hT).hom =
      (cokernelKernelIso η u v w hS).hom ≫ restrictionKernelMap η η' α β hη := by
  apply (cancel_epi (cokernel.π u)).1
  simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc,
    cokernelKernelIso_π, cokernelKernelIso_π_assoc]
  exact (restrictionRowMap η η' α β hη u v w u' v' w' aU aV h₁₂ h₂₃).comm₂₃

include h₂₃ in
/-- The inverse chart carries the same original quotient map back to the actual restriction kernel. -/
theorem cokernelKernelIso_inv_naturality
    (hS : (ShortComplex.mk u v w).ShortExact)
    (hT : (ShortComplex.mk u' v' w').ShortExact) :
    (cokernelKernelIso η u v w hS).inv ≫ cokernel.map u u' aU aV h₁₂.symm =
      restrictionKernelMap η η' α β hη ≫ (cokernelKernelIso η' u' v' w' hT).inv := by
  apply (cancel_mono (cokernelKernelIso η' u' v' w' hT).hom).1
  rw [Category.assoc, cokernelKernelIso_naturality η η' α β hη u v w u' v' w'
    aU aV h₁₂ h₂₃ hS hT]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end Rows

end CategoryTheory.Limits.SequentialLimOneRestriction
