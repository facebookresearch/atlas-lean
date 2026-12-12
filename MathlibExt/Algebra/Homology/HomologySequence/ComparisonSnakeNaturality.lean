/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonSnake

/-!
# Naturality of the comparison snake diagram

A commuting square between morphisms of short complexes acts on their
canonical component kernel and cokernel rows. The universal properties of
these rows construct a morphism of snake inputs. Consequently the actual
snake connecting morphisms commute with the maps on the endpoint kernels
and cokernels. All four rows are short exact in an arbitrary abelian category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S T S' T' : ShortComplex C}

private theorem comparisonSquareτ₁ (φ : S ⟶ T) (φ' : S' ⟶ T')
    (u : S ⟶ S') (v : T ⟶ T') (h : φ ≫ v = u ≫ φ') :
    φ.τ₁ ≫ v.τ₁ = u.τ₁ ≫ φ'.τ₁ := by
  simpa only [ShortComplex.comp_τ₁] using congrArg (fun f => f.τ₁) h

private theorem comparisonSquareτ₃ (φ : S ⟶ T) (φ' : S' ⟶ T')
    (u : S ⟶ S') (v : T ⟶ T') (h : φ ≫ v = u ≫ φ') :
    φ.τ₃ ≫ v.τ₃ = u.τ₃ ≫ φ'.τ₃ := by
  simpa only [ShortComplex.comp_τ₃] using congrArg (fun f => f.τ₃) h

/-- The canonical kernel rows are mapped using their kernel universal property. -/
def comparisonKernelRowMap (φ : S ⟶ T) (φ' : S' ⟶ T')
    (u : S ⟶ S') (v : T ⟶ T') (h : φ ≫ v = u ≫ φ') :
    comparisonKernelRow φ ⟶ comparisonKernelRow φ' :=
  (comparisonKernelRowIsKernel φ').lift
    (KernelFork.ofι (comparisonKernelRowInclusion φ ≫ u) (by
      rw [Category.assoc, ← h, ← Category.assoc,
        comparisonKernelRowInclusion_zero, zero_comp]))

/-- The kernel-row map preserves the original inclusion and the upper row map. -/
@[reassoc]
theorem comparisonKernelRowMap_inclusion (φ : S ⟶ T) (φ' : S' ⟶ T')
    (u : S ⟶ S') (v : T ⟶ T') (h : φ ≫ v = u ≫ φ') :
    comparisonKernelRowMap φ φ' u v h ≫ comparisonKernelRowInclusion φ' =
      comparisonKernelRowInclusion φ ≫ u :=
  (comparisonKernelRowIsKernel φ').fac _ WalkingParallelPair.zero

/-- The canonical cokernel rows are mapped using their cokernel universal property. -/
def comparisonCokernelRowMap (φ : S ⟶ T) (φ' : S' ⟶ T')
    (u : S ⟶ S') (v : T ⟶ T') (h : φ ≫ v = u ≫ φ') :
    comparisonCokernelRow φ ⟶ comparisonCokernelRow φ' :=
  (comparisonCokernelRowIsCokernel φ).desc
    (CokernelCofork.ofπ (v ≫ comparisonCokernelRowProjection φ') (by
      rw [← Category.assoc, h, Category.assoc,
        comparisonCokernelRowProjection_zero, comp_zero]))

/-- The cokernel-row map preserves the original projection and the lower row map. -/
@[reassoc]
theorem comparisonCokernelRowMap_projection (φ : S ⟶ T) (φ' : S' ⟶ T')
    (u : S ⟶ S') (v : T ⟶ T') (h : φ ≫ v = u ≫ φ') :
    comparisonCokernelRowProjection φ ≫ comparisonCokernelRowMap φ φ' u v h =
      v ≫ comparisonCokernelRowProjection φ' :=
  (comparisonCokernelRowIsCokernel φ).fac _ WalkingParallelPair.one

/-- The final kernel-row component is the native map on the component kernels. -/
theorem comparisonKernelRowMap_τ₃ (φ : S ⟶ T) (φ' : S' ⟶ T')
    (u : S ⟶ S') (v : T ⟶ T') (h : φ ≫ v = u ≫ φ') :
    (comparisonKernelRowMap φ φ' u v h).τ₃ =
      kernel.map φ.τ₃ φ'.τ₃ u.τ₃ v.τ₃ (comparisonSquareτ₃ φ φ' u v h) := by
  apply (cancel_mono (kernel.ι φ'.τ₃)).1
  rw [kernel.lift_ι]
  simpa only [ShortComplex.comp_τ₃, comparisonKernelRowInclusion, ShortComplex.homMk] using
    congrArg (fun f => f.τ₃) (comparisonKernelRowMap_inclusion φ φ' u v h)

/-- The first cokernel-row component is the native map on the component cokernels. -/
theorem comparisonCokernelRowMap_τ₁ (φ : S ⟶ T) (φ' : S' ⟶ T')
    (u : S ⟶ S') (v : T ⟶ T') (h : φ ≫ v = u ≫ φ') :
    (comparisonCokernelRowMap φ φ' u v h).τ₁ =
      cokernel.map φ.τ₁ φ'.τ₁ u.τ₁ v.τ₁ (comparisonSquareτ₁ φ φ' u v h) := by
  apply (cancel_epi (cokernel.π φ.τ₁)).1
  rw [cokernel.π_desc]
  simpa only [ShortComplex.comp_τ₁, comparisonCokernelRowProjection, ShortComplex.homMk] using
    congrArg (fun f => f.τ₁) (comparisonCokernelRowMap_projection φ φ' u v h)

/-- A commuting square between two comparisons of short exact rows constructs
a morphism of their canonical snake inputs. -/
def comparisonSnakeMap (φ : S ⟶ T) (φ' : S' ⟶ T')
    (u : S ⟶ S') (v : T ⟶ T') (h : φ ≫ v = u ≫ φ')
    (hS : S.ShortExact) (hT : T.ShortExact)
    (hS' : S'.ShortExact) (hT' : T'.ShortExact) :
    comparisonSnakeInput φ hS hT ⟶ comparisonSnakeInput φ' hS' hT' where
  f₀ := comparisonKernelRowMap φ φ' u v h
  f₁ := u
  f₂ := v
  f₃ := comparisonCokernelRowMap φ φ' u v h
  comm₀₁ := comparisonKernelRowMap_inclusion φ φ' u v h
  comm₁₂ := h.symm
  comm₂₃ := (comparisonCokernelRowMap_projection φ φ' u v h).symm

/-- The actual snake connector commutes with the induced endpoint kernel and
cokernel maps. -/
@[reassoc]
theorem comparisonSnake_connecting_naturality (φ : S ⟶ T) (φ' : S' ⟶ T')
    (u : S ⟶ S') (v : T ⟶ T') (h : φ ≫ v = u ≫ φ')
    (hS : S.ShortExact) (hT : T.ShortExact)
    (hS' : S'.ShortExact) (hT' : T'.ShortExact) :
    (comparisonSnakeInput φ hS hT).δ ≫
        cokernel.map φ.τ₁ φ'.τ₁ u.τ₁ v.τ₁ (comparisonSquareτ₁ φ φ' u v h) =
      kernel.map φ.τ₃ φ'.τ₃ u.τ₃ v.τ₃ (comparisonSquareτ₃ φ φ' u v h) ≫
        (comparisonSnakeInput φ' hS' hT').δ := by
  simpa only [comparisonSnakeMap, comparisonKernelRowMap_τ₃,
    comparisonCokernelRowMap_τ₁] using
    SnakeInput.naturality_δ (comparisonSnakeMap φ φ' u v h hS hT hS' hT')

end CategoryTheory.ShortComplex
