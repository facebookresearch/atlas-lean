/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.BoundarySnakeNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.ExactBoundarySnake
public import Mathlib.CategoryTheory.NatIso

/-!
# Naturality in exact boundary coefficient functors

A natural transformation between exact additive coefficient functors induces
kernel and cokernel maps for their images of a short exact diagram. The row
square comes from coefficient naturality on the original morphism. The snake
connecting maps commute with those defect maps, and the preserved-kernel and
preserved-cokernel charts commute with the original coefficient components.

Identity and composite coefficient transformations retain the same defect
maps. A coefficient natural isomorphism gives isomorphisms on both defects.
The construction applies to each fixed positive spectral-sequence boundary
sequence through its finite coefficient image.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.ShortComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F G H : C ⥤ D} {R₁ R₂ : ShortComplex C}

/-- The third coefficient components induce the kernel map of the mapped quotient morphism. -/
def canonicalSnakeCoefficientKernelMap (α : F ⟶ G) (φ : R₁ ⟶ R₂) :
    kernel (F.map φ.τ₃) ⟶ kernel (G.map φ.τ₃) :=
  kernel.map (F.map φ.τ₃) (G.map φ.τ₃) (α.app R₁.X₃) (α.app R₂.X₃)
    (α.naturality φ.τ₃)

/-- The first coefficient components induce the cokernel map of the mapped boundary morphism. -/
def canonicalSnakeCoefficientCokernelMap (α : F ⟶ G) (φ : R₁ ⟶ R₂) :
    cokernel (F.map φ.τ₁) ⟶ cokernel (G.map φ.τ₁) :=
  cokernel.map (F.map φ.τ₁) (G.map φ.τ₁) (α.app R₁.X₁) (α.app R₂.X₁)
    (α.naturality φ.τ₁)

@[reassoc]
theorem canonicalSnakeCoefficientKernelMap_ι (α : F ⟶ G) (φ : R₁ ⟶ R₂) :
    canonicalSnakeCoefficientKernelMap α φ ≫ kernel.ι (G.map φ.τ₃) =
      kernel.ι (F.map φ.τ₃) ≫ α.app R₁.X₃ := by
  simp only [canonicalSnakeCoefficientKernelMap, kernel.map, kernel.lift_ι]

@[reassoc]
theorem canonicalSnakeCoefficientCokernelMap_π (α : F ⟶ G) (φ : R₁ ⟶ R₂) :
    cokernel.π (F.map φ.τ₁) ≫ canonicalSnakeCoefficientCokernelMap α φ =
      α.app R₂.X₁ ≫ cokernel.π (G.map φ.τ₁) := by
  simp only [canonicalSnakeCoefficientCokernelMap, cokernel.map, cokernel.π_desc]

theorem canonicalSnakeCoefficientKernelMap_id (φ : R₁ ⟶ R₂) :
    canonicalSnakeCoefficientKernelMap (𝟙 F) φ = 𝟙 _ := by
  simp [canonicalSnakeCoefficientKernelMap]

theorem canonicalSnakeCoefficientCokernelMap_id (φ : R₁ ⟶ R₂) :
    canonicalSnakeCoefficientCokernelMap (𝟙 F) φ = 𝟙 _ := by
  simp [canonicalSnakeCoefficientCokernelMap]

/-- Kernel maps preserve composition of coefficient transformations. -/
theorem canonicalSnakeCoefficientKernelMap_comp (α : F ⟶ G) (β : G ⟶ H)
    (φ : R₁ ⟶ R₂) :
    canonicalSnakeCoefficientKernelMap α φ ≫ canonicalSnakeCoefficientKernelMap β φ =
      canonicalSnakeCoefficientKernelMap (α ≫ β) φ := by
  apply (cancel_mono (kernel.ι (H.map φ.τ₃))).1
  simp only [Category.assoc, canonicalSnakeCoefficientKernelMap_ι,
    canonicalSnakeCoefficientKernelMap_ι_assoc, NatTrans.comp_app]

/-- Cokernel maps preserve composition of coefficient transformations. -/
theorem canonicalSnakeCoefficientCokernelMap_comp (α : F ⟶ G) (β : G ⟶ H)
    (φ : R₁ ⟶ R₂) :
    canonicalSnakeCoefficientCokernelMap α φ ≫ canonicalSnakeCoefficientCokernelMap β φ =
      canonicalSnakeCoefficientCokernelMap (α ≫ β) φ := by
  apply (cancel_epi (cokernel.π (F.map φ.τ₁))).1
  simp only [Category.assoc, canonicalSnakeCoefficientCokernelMap_π,
    canonicalSnakeCoefficientCokernelMap_π_assoc, NatTrans.comp_app]

theorem isIso_canonicalSnakeCoefficientKernelMap (e : F ≅ G) (φ : R₁ ⟶ R₂) :
    IsIso (canonicalSnakeCoefficientKernelMap e.hom φ) := by
  dsimp only [canonicalSnakeCoefficientKernelMap]
  infer_instance

theorem isIso_canonicalSnakeCoefficientCokernelMap (e : F ≅ G) (φ : R₁ ⟶ R₂) :
    IsIso (canonicalSnakeCoefficientCokernelMap e.hom φ) := by
  dsimp only [canonicalSnakeCoefficientCokernelMap]
  infer_instance

variable [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Coefficient naturality on each component derives the square of mapped short complexes. -/
theorem canonicalSnakeCoefficientSquare (α : F ⟶ G) (φ : R₁ ⟶ R₂) :
    F.mapShortComplex.map φ ≫ R₂.mapNatTrans α =
      R₁.mapNatTrans α ≫ G.mapShortComplex.map φ := by
  apply Hom.ext
  · change F.map φ.τ₁ ≫ α.app R₂.X₁ = α.app R₁.X₁ ≫ G.map φ.τ₁
    exact α.naturality _
  · change F.map φ.τ₂ ≫ α.app R₂.X₂ = α.app R₁.X₂ ≫ G.map φ.τ₂
    exact α.naturality _
  · change F.map φ.τ₃ ≫ α.app R₂.X₃ = α.app R₁.X₃ ≫ G.map φ.τ₃
    exact α.naturality _

/-- The kernel comparison chart preserves the original coefficient component at the kernel. -/
@[reassoc]
theorem canonicalSnakeCoefficientKernelChart (α : F ⟶ G) (φ : R₁ ⟶ R₂) :
    (PreservesKernel.iso F φ.τ₃).hom ≫ canonicalSnakeCoefficientKernelMap α φ =
      α.app (kernel φ.τ₃) ≫ (PreservesKernel.iso G φ.τ₃).hom := by
  apply (cancel_mono (kernel.ι (G.map φ.τ₃))).1
  simp only [Category.assoc, canonicalSnakeCoefficientKernelMap_ι,
    PreservesKernel.iso_hom, kernelComparison_comp_ι, kernelComparison_comp_ι_assoc]
  exact α.naturality (kernel.ι φ.τ₃)

/-- The cokernel comparison chart preserves the original coefficient component at the cokernel. -/
@[reassoc]
theorem canonicalSnakeCoefficientCokernelChart (α : F ⟶ G) (φ : R₁ ⟶ R₂) :
    (PreservesCokernel.iso F φ.τ₁).hom ≫ canonicalSnakeCoefficientCokernelMap α φ =
      α.app (cokernel φ.τ₁) ≫ (PreservesCokernel.iso G φ.τ₁).hom := by
  apply (cancel_epi (F.map (cokernel.π φ.τ₁))).1
  simp only [Category.assoc, PreservesCokernel.π_iso_hom_assoc,
    canonicalSnakeCoefficientCokernelMap_π, α.naturality_assoc,
    PreservesCokernel.π_iso_hom]

/-- Mapped connecting morphisms are natural in the exact coefficient functor. -/
@[reassoc]
theorem canonicalSnakeConnecting_coefficient_naturality (α : F ⟶ G) (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) :
    canonicalSnakeConnecting (F.mapShortComplex.map φ)
        (h₁.map_of_exact F) (h₂.map_of_exact F) ≫
          canonicalSnakeCoefficientCokernelMap α φ =
      canonicalSnakeCoefficientKernelMap α φ ≫
        canonicalSnakeConnecting (G.mapShortComplex.map φ)
          (h₁.map_of_exact G) (h₂.map_of_exact G) :=
  canonicalSnakeConnecting_naturality (F.mapShortComplex.map φ) (G.mapShortComplex.map φ)
    (h₁.map_of_exact F) (h₂.map_of_exact F) (h₁.map_of_exact G) (h₂.map_of_exact G)
    (R₁.mapNatTrans α) (R₂.mapNatTrans α) (canonicalSnakeCoefficientSquare α φ)

end CategoryTheory.ShortComplex

namespace CategoryTheory.SpectralSequence

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ} {S T : SpectralSequence C c r₀}

/-- The same coefficient square commutes with the connecting map at each finite positive stage. -/
@[reassoc]
theorem positiveBoundaryMappedConnecting_coefficient_naturality (α : F ⟶ G)
    (φ : S ⟶ T) (i : κ) (k : ℕ) :
    positiveBoundaryMappedConnecting F φ i k ≫
        ShortComplex.canonicalSnakeCoefficientCokernelMap α
          (positiveBoundaryQuotientSequenceMap φ i k) =
      ShortComplex.canonicalSnakeCoefficientKernelMap α
          (positiveBoundaryQuotientSequenceMap φ i k) ≫
        positiveBoundaryMappedConnecting G φ i k :=
  ShortComplex.canonicalSnakeConnecting_coefficient_naturality α
    (positiveBoundaryQuotientSequenceMap φ i k)
    (positiveBoundaryQuotientSequence_shortExact S i k)
    (positiveBoundaryQuotientSequence_shortExact T i k)

end CategoryTheory.SpectralSequence
