/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonKernel
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The kernel and cokernel sequence of a cohomology comparison

The component kernels and cokernels of a morphism of short complexes form
short complexes with their canonical maps. They supply the kernel fork and
cokernel cofork in the snake diagram.

Applying this construction to the compressed homology sequences gives the
six-term comparison sequence. Its first map is the comparison-kernel map
into first-complex homology. The connecting morphism is characterized by
compatible lifts in the compressed sequences.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S T : ShortComplex C}

/-- The component kernel row, with the maps induced by the horizontal arrows. -/
def comparisonKernelRow (φ : S ⟶ T) : ShortComplex C :=
  ShortComplex.mk
    (kernel.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂)
    (kernel.map φ.τ₂ φ.τ₃ S.g T.g φ.comm₂₃) (by
      apply (cancel_mono (kernel.ι φ.τ₃)).1
      simp only [kernel.map, Category.assoc, kernel.lift_ι,
        kernel.lift_ι_assoc, S.zero, comp_zero, zero_comp])

/-- The component cokernel row, with the maps induced by the horizontal arrows. -/
def comparisonCokernelRow (φ : S ⟶ T) : ShortComplex C :=
  ShortComplex.mk
    (cokernel.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂)
    (cokernel.map φ.τ₂ φ.τ₃ S.g T.g φ.comm₂₃) (by
      apply (cancel_epi (cokernel.π φ.τ₁)).1
      simp only [cokernel.map, Category.assoc, cokernel.π_desc,
        cokernel.π_desc_assoc, comp_zero]
      rw [← Category.assoc T.f T.g (cokernel.π φ.τ₃), T.zero, zero_comp])

/-- The three kernel inclusions give the inclusion of the kernel row. -/
def comparisonKernelRowInclusion (φ : S ⟶ T) : comparisonKernelRow φ ⟶ S :=
  ShortComplex.homMk (kernel.ι φ.τ₁) (kernel.ι φ.τ₂) (kernel.ι φ.τ₃)
    (kernel.lift_ι _ _ _).symm (kernel.lift_ι _ _ _).symm

/-- The three cokernel projections give the projection onto the cokernel row. -/
def comparisonCokernelRowProjection (φ : S ⟶ T) : T ⟶ comparisonCokernelRow φ :=
  ShortComplex.homMk (cokernel.π φ.τ₁) (cokernel.π φ.τ₂) (cokernel.π φ.τ₃)
    (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _)

@[reassoc]
theorem comparisonKernelRowInclusion_zero (φ : S ⟶ T) :
    comparisonKernelRowInclusion φ ≫ φ = 0 := by
  ext <;> simp only [comparisonKernelRowInclusion, ShortComplex.homMk, ShortComplex.comp_τ₁,
    ShortComplex.comp_τ₂, ShortComplex.comp_τ₃, ShortComplex.zero_τ₁,
    ShortComplex.zero_τ₂, ShortComplex.zero_τ₃, kernel.condition]

@[reassoc]
theorem comparisonCokernelRowProjection_zero (φ : S ⟶ T) :
    φ ≫ comparisonCokernelRowProjection φ = 0 := by
  ext <;> simp only [comparisonCokernelRowProjection, ShortComplex.homMk, ShortComplex.comp_τ₁,
    ShortComplex.comp_τ₂, ShortComplex.comp_τ₃, ShortComplex.zero_τ₁,
    ShortComplex.zero_τ₂, ShortComplex.zero_τ₃, cokernel.condition]

/-- The component kernel row is the kernel in the category of short complexes. -/
def comparisonKernelRowIsKernel (φ : S ⟶ T) :
    IsLimit (KernelFork.ofι (comparisonKernelRowInclusion φ)
      (comparisonKernelRowInclusion_zero φ)) := by
  apply ShortComplex.isLimitOfIsLimitπ
  · exact (isLimitMapConeForkEquiv' (ShortComplex.π₁ : ShortComplex C ⥤ C)
      (comparisonKernelRowInclusion_zero φ)).symm (kernelIsKernel φ.τ₁)
  · exact (isLimitMapConeForkEquiv' (ShortComplex.π₂ : ShortComplex C ⥤ C)
      (comparisonKernelRowInclusion_zero φ)).symm (kernelIsKernel φ.τ₂)
  · exact (isLimitMapConeForkEquiv' (ShortComplex.π₃ : ShortComplex C ⥤ C)
      (comparisonKernelRowInclusion_zero φ)).symm (kernelIsKernel φ.τ₃)

/-- The component cokernel row is the cokernel in the category of short complexes. -/
def comparisonCokernelRowIsCokernel (φ : S ⟶ T) :
    IsColimit (CokernelCofork.ofπ (comparisonCokernelRowProjection φ)
      (comparisonCokernelRowProjection_zero φ)) := by
  apply ShortComplex.isColimitOfIsColimitπ
  · exact (isColimitMapCoconeCoforkEquiv' (ShortComplex.π₁ : ShortComplex C ⥤ C)
      (comparisonCokernelRowProjection_zero φ)).symm (cokernelIsCokernel φ.τ₁)
  · exact (isColimitMapCoconeCoforkEquiv' (ShortComplex.π₂ : ShortComplex C ⥤ C)
      (comparisonCokernelRowProjection_zero φ)).symm (cokernelIsCokernel φ.τ₂)
  · exact (isColimitMapCoconeCoforkEquiv' (ShortComplex.π₃ : ShortComplex C ⥤ C)
      (comparisonCokernelRowProjection_zero φ)).symm (cokernelIsCokernel φ.τ₃)

/-- Canonical component rows construct a snake input from two short exact rows. -/
def comparisonSnakeInput (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) :
    SnakeInput C where
  L₀ := comparisonKernelRow φ
  L₁ := S
  L₂ := T
  L₃ := comparisonCokernelRow φ
  v₀₁ := comparisonKernelRowInclusion φ
  v₁₂ := φ
  v₂₃ := comparisonCokernelRowProjection φ
  w₀₂ := comparisonKernelRowInclusion_zero φ
  w₁₃ := comparisonCokernelRowProjection_zero φ
  h₀ := comparisonKernelRowIsKernel φ
  h₃ := comparisonCokernelRowIsCokernel φ
  L₁_exact := hS.exact
  epi_L₁_g := hS.epi_g
  L₂_exact := hT.exact
  mono_L₂_f := hT.mono_f

end CategoryTheory.ShortComplex

namespace HomologicalComplex.HomologySequence.ComparisonKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {S T : ShortComplex (HomologicalComplex C c)}

/-- The compressed homology comparison supplies the canonical snake diagram. -/
def homologyComparisonSnakeInput (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) : ShortComplex.SnakeInput C :=
  ShortComplex.comparisonSnakeInput (extensionSequenceMap φ hS hT i j hij)
    (extensionSequence_shortExact S hS i j hij)
    (extensionSequence_shortExact T hT i j hij)

/-- The first kernel-row arrow is the comparison-kernel morphism. -/
theorem homologyComparisonSnakeInput_first (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : ι) (hij : c.Rel i j) :
    (homologyComparisonSnakeInput φ hS hT i j hij).L₀.f =
      extraKernelToHomologyKernel φ hS hT i j hij := rfl

/-- The comparison-kernel row is exact, with its first arrow equal to the connecting-kernel morphism. -/
theorem homologyComparisonSnakeInput_kernel_exact (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : ι) (hij : c.Rel i j) :
    (homologyComparisonSnakeInput φ hS hT i j hij).L₀.Exact :=
  (homologyComparisonSnakeInput φ hS hT i j hij).L₀_exact

/-- The comparison connector goes from the homology kernel to the preceding cokernel. -/
def kernelCokernelConnecting (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    kernel (kernelMap φ j) ⟶ cokernel (cokernelMap φ i) :=
  (homologyComparisonSnakeInput φ hS hT i j hij).δ

/-- Compatible lifts determine the comparison connector on its representatives. -/
theorem kernelCokernelConnecting_eq (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : ι) (hij : c.Rel i j)
    {A : C} (x₃ : A ⟶ kernel (kernelMap φ j))
    (x₂ : A ⟶ S.X₁.homology j) (x₁ : A ⟶ cokernelTerm T i)
    (h₂ : x₂ ≫ homologyKernelLift S j = x₃ ≫ kernel.ι (kernelMap φ j))
    (h₁ : x₁ ≫ connectingDesc T hT i j hij =
      x₂ ≫ HomologicalComplex.homologyMap φ.τ₁ j) :
    x₃ ≫ kernelCokernelConnecting φ hS hT i j hij =
      x₁ ≫ cokernel.π (cokernelMap φ i) :=
  (homologyComparisonSnakeInput φ hS hT i j hij).δ_eq x₃ x₂ x₁ h₂ h₁

/-- The snake sequence is exact for the canonical cohomology comparison maps. -/
theorem homologyComparisonSnakeInput_exact (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : ι) (hij : c.Rel i j) :
    (homologyComparisonSnakeInput φ hS hT i j hij).composableArrows.Exact :=
  (homologyComparisonSnakeInput φ hS hT i j hij).snake_lemma

end HomologicalComplex.HomologySequence.ComparisonKernel
