/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.BoundarySnakeFiveTerm

/-!
# Naturality of boundary snake connecting morphisms

A commuting square between morphisms of short exact complexes induces a
morphism between their kernel-cokernel snake diagrams. The kernel and
cokernel charts commute with these induced maps, so the connecting map
is natural in the square. Identity squares and composition retain the
same kernel and cokernel maps.

For full spectral-sequence morphisms, a commuting square induces the
corresponding square of boundary-cycle-quotient sequences. Its connecting
map therefore commutes with the induced quotient-kernel and boundary-cokernel
maps. All coordinates and genuine infinity boundary subobjects are retained.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {R₁ R₂ T₁ T₂ U₁ U₂ : ShortComplex C}

/-- A commuting square induces the four maps of the kernel-cokernel snake diagram. -/
def canonicalSnakeInputMap (φ : R₁ ⟶ R₂) (ψ : T₁ ⟶ T₂)
    (hR₁ : R₁.ShortExact) (hR₂ : R₂.ShortExact)
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact)
    (a : R₁ ⟶ T₁) (b : R₂ ⟶ T₂) (w : φ ≫ b = a ≫ ψ) :
    canonicalSnakeInput φ hR₁ hR₂ ⟶ canonicalSnakeInput ψ hT₁ hT₂ where
  f₀ := kernel.map φ ψ a b w
  f₁ := a
  f₂ := b
  f₃ := cokernel.map φ ψ a b w
  comm₀₁ := by simp only [canonicalSnakeInput, kernel.map, kernel.lift_ι]
  comm₁₂ := w.symm
  comm₂₃ := by simp only [canonicalSnakeInput, cokernel.map, cokernel.π_desc]

/-- The kernel chart carries the diagram map to the kernel map of third components. -/
@[reassoc]
theorem canonicalSnakeKernelThirdIso_naturality (φ : R₁ ⟶ R₂) (ψ : T₁ ⟶ T₂)
    (hR₁ : R₁.ShortExact) (hR₂ : R₂.ShortExact)
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact)
    (a : R₁ ⟶ T₁) (b : R₂ ⟶ T₂) (w : φ ≫ b = a ≫ ψ) :
    (canonicalSnakeInputMap φ ψ hR₁ hR₂ hT₁ hT₂ a b w).f₀.τ₃ ≫
        (canonicalSnakeKernelThirdIso ψ hT₁ hT₂).hom =
      (canonicalSnakeKernelThirdIso φ hR₁ hR₂).hom ≫
        kernel.map φ.τ₃ ψ.τ₃ a.τ₃ b.τ₃ (by simpa only [comp_τ₃] using congrArg Hom.τ₃ w) := by
  apply (cancel_mono (kernel.ι ψ.τ₃)).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι,
    canonicalSnakeKernelThirdIso_hom_ι, canonicalSnakeKernelThirdIso_hom_ι_assoc]
  simpa only [comp_τ₃] using congrArg Hom.τ₃
    (canonicalSnakeInputMap φ ψ hR₁ hR₂ hT₁ hT₂ a b w).comm₀₁

/-- The cokernel chart carries the diagram map to the cokernel map of first components. -/
@[reassoc]
theorem canonicalSnakeCokernelFirstIso_naturality (φ : R₁ ⟶ R₂) (ψ : T₁ ⟶ T₂)
    (hR₁ : R₁.ShortExact) (hR₂ : R₂.ShortExact)
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact)
    (a : R₁ ⟶ T₁) (b : R₂ ⟶ T₂) (w : φ ≫ b = a ≫ ψ) :
    (canonicalSnakeInputMap φ ψ hR₁ hR₂ hT₁ hT₂ a b w).f₃.τ₁ ≫
        (canonicalSnakeCokernelFirstIso ψ hT₁ hT₂).hom =
      (canonicalSnakeCokernelFirstIso φ hR₁ hR₂).hom ≫
        cokernel.map φ.τ₁ ψ.τ₁ a.τ₁ b.τ₁ (by simpa only [comp_τ₁] using congrArg Hom.τ₁ w) := by
  apply (cancel_epi (canonicalSnakeInput φ hR₁ hR₂).v₂₃.τ₁).1
  have h := congrArg Hom.τ₁ (canonicalSnakeInputMap φ ψ hR₁ hR₂ hT₁ hT₂ a b w).comm₂₃
  simp only [comp_τ₁] at h
  rw [← Category.assoc, ← h, Category.assoc, canonicalSnakeCokernelFirstIso_π_hom,
    ← Category.assoc, canonicalSnakeCokernelFirstIso_π_hom]
  simp only [cokernel.map, cokernel.π_desc]

/-- The inverse kernel chart also commutes with the square. -/
@[reassoc]
theorem canonicalSnakeKernelThirdIso_inv_naturality (φ : R₁ ⟶ R₂) (ψ : T₁ ⟶ T₂)
    (hR₁ : R₁.ShortExact) (hR₂ : R₂.ShortExact)
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact)
    (a : R₁ ⟶ T₁) (b : R₂ ⟶ T₂) (w : φ ≫ b = a ≫ ψ) :
    kernel.map φ.τ₃ ψ.τ₃ a.τ₃ b.τ₃ (by simpa only [comp_τ₃] using congrArg Hom.τ₃ w) ≫
        (canonicalSnakeKernelThirdIso ψ hT₁ hT₂).inv =
      (canonicalSnakeKernelThirdIso φ hR₁ hR₂).inv ≫
        (canonicalSnakeInputMap φ ψ hR₁ hR₂ hT₁ hT₂ a b w).f₀.τ₃ := by
  apply (cancel_mono (canonicalSnakeKernelThirdIso ψ hT₁ hT₂).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    canonicalSnakeKernelThirdIso_naturality φ ψ hR₁ hR₂ hT₁ hT₂ a b w,
    Iso.inv_hom_id_assoc]

/-- The connecting morphism commutes with the induced kernel and cokernel maps. -/
@[reassoc]
theorem canonicalSnakeConnecting_naturality (φ : R₁ ⟶ R₂) (ψ : T₁ ⟶ T₂)
    (hR₁ : R₁.ShortExact) (hR₂ : R₂.ShortExact)
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact)
    (a : R₁ ⟶ T₁) (b : R₂ ⟶ T₂) (w : φ ≫ b = a ≫ ψ) :
    canonicalSnakeConnecting φ hR₁ hR₂ ≫
        cokernel.map φ.τ₁ ψ.τ₁ a.τ₁ b.τ₁ (by simpa only [comp_τ₁] using congrArg Hom.τ₁ w) =
      kernel.map φ.τ₃ ψ.τ₃ a.τ₃ b.τ₃ (by simpa only [comp_τ₃] using congrArg Hom.τ₃ w) ≫
        canonicalSnakeConnecting ψ hT₁ hT₂ := by
  simp only [canonicalSnakeConnecting, Category.assoc]
  rw [← canonicalSnakeCokernelFirstIso_naturality φ ψ hR₁ hR₂ hT₁ hT₂ a b w,
    SnakeInput.naturality_δ_assoc,
    ← canonicalSnakeKernelThirdIso_inv_naturality_assoc φ ψ hR₁ hR₂ hT₁ hT₂ a b w]

/-- The identity square induces the identity snake-diagram morphism. -/
theorem canonicalSnakeInputMap_id (φ : R₁ ⟶ R₂)
    (hR₁ : R₁.ShortExact) (hR₂ : R₂.ShortExact) :
    canonicalSnakeInputMap φ φ hR₁ hR₂ hR₁ hR₂ (𝟙 _) (𝟙 _) (by simp) = 𝟙 _ := by
  apply SnakeInput.Hom.ext <;> simp [canonicalSnakeInputMap]

/-- Composing squares composes their induced snake-diagram morphisms. -/
theorem canonicalSnakeInputMap_comp (φ : R₁ ⟶ R₂) (ψ : T₁ ⟶ T₂) (χ : U₁ ⟶ U₂)
    (hR₁ : R₁.ShortExact) (hR₂ : R₂.ShortExact)
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact)
    (hU₁ : U₁.ShortExact) (hU₂ : U₂.ShortExact)
    (a : R₁ ⟶ T₁) (b : R₂ ⟶ T₂) (w : φ ≫ b = a ≫ ψ)
    (a' : T₁ ⟶ U₁) (b' : T₂ ⟶ U₂) (w' : ψ ≫ b' = a' ≫ χ) :
    canonicalSnakeInputMap φ χ hR₁ hR₂ hU₁ hU₂ (a ≫ a') (b ≫ b')
        (by rw [← Category.assoc, w, Category.assoc, w', Category.assoc]) =
      canonicalSnakeInputMap φ ψ hR₁ hR₂ hT₁ hT₂ a b w ≫
        canonicalSnakeInputMap ψ χ hT₁ hT₂ hU₁ hU₂ a' b' w' := by
  apply SnakeInput.Hom.ext
  · apply (cancel_mono (kernel.ι χ)).1
    simp [canonicalSnakeInputMap, kernel.map, Category.assoc]
  · rfl
  · rfl
  · apply (cancel_epi (cokernel.π φ)).1
    simp [canonicalSnakeInputMap, cokernel.map, Category.assoc]

end CategoryTheory.ShortComplex

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {S T S' T' : SpectralSequence C c r₀}
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- A full-morphism square induces the boundary-cycle-quotient square at the same index. -/
theorem infinityBoundaryQuotientSequenceMap_square
    (φ : S ⟶ T) (ψ : S' ⟶ T') (a : S ⟶ S') (b : T ⟶ T')
    (w : φ ≫ b = a ≫ ψ) (i : κ) :
    infinityBoundaryQuotientSequenceMap φ i ≫ infinityBoundaryQuotientSequenceMap b i =
      infinityBoundaryQuotientSequenceMap a i ≫ infinityBoundaryQuotientSequenceMap ψ i := by
  rw [← infinityBoundaryQuotientSequenceMap_comp, w, infinityBoundaryQuotientSequenceMap_comp]

/-- Genuine infinity connecting morphisms are natural in a square of full morphisms. -/
@[reassoc]
theorem infinityBoundaryConnecting_naturality
    (φ : S ⟶ T) (ψ : S' ⟶ T') (a : S ⟶ S') (b : T ⟶ T')
    (w : φ ≫ b = a ≫ ψ) (i : κ) :
    infinityBoundaryConnecting φ i ≫
        cokernel.map (initialPageBoundariesInfinityMap φ i) (initialPageBoundariesInfinityMap ψ i)
          (initialPageBoundariesInfinityMap a i) (initialPageBoundariesInfinityMap b i)
          (by simpa only [ShortComplex.comp_τ₁] using congrArg ShortComplex.Hom.τ₁
            (infinityBoundaryQuotientSequenceMap_square φ ψ a b w i)) =
      kernel.map (initialPageInfinityMap φ i) (initialPageInfinityMap ψ i)
          (initialPageInfinityMap a i) (initialPageInfinityMap b i)
          (by simpa only [ShortComplex.comp_τ₃] using congrArg ShortComplex.Hom.τ₃
            (infinityBoundaryQuotientSequenceMap_square φ ψ a b w i)) ≫
        infinityBoundaryConnecting ψ i :=
  ShortComplex.canonicalSnakeConnecting_naturality _ _
    (infinityBoundaryQuotientSequence_shortExact S i)
    (infinityBoundaryQuotientSequence_shortExact T i)
    (infinityBoundaryQuotientSequence_shortExact S' i)
    (infinityBoundaryQuotientSequence_shortExact T' i)
    (infinityBoundaryQuotientSequenceMap a i) (infinityBoundaryQuotientSequenceMap b i)
    (infinityBoundaryQuotientSequenceMap_square φ ψ a b w i)

end CategoryTheory.SpectralSequence
