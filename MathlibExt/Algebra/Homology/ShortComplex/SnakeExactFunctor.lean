/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Exact-functor preservation of the NATIVE Snake connecting map

Finite exactness maps every original row and kernel/cokernel certificate to
the native image Snake input. Applying the native positive δ_eq to the image
of the ORIGINAL pullback cover proves that its connecting map is H.map δ.
No preservation of products or expected connecting-map square is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.ShortComplex.SnakeInput

variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

local instance exactFunctor_preservesMonomorphisms : H.PreservesMonomorphisms :=
  CategoryTheory.preservesMonomorphisms_of_preservesLimitsOfShape H

local instance exactFunctor_preservesEpimorphisms : H.PreservesEpimorphisms :=
  CategoryTheory.preservesEpimorphisms_of_preservesColimitsOfShape H

local instance exactFunctor_preservesHomology : H.PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels H

/-- Map the ORIGINAL native Snake certificates using actual finite exactness. -/
def mapExact (S : SnakeInput C) : SnakeInput D where
  L₀ := S.L₀.map H
  L₁ := S.L₁.map H
  L₂ := S.L₂.map H
  L₃ := S.L₃.map H
  v₀₁ := H.mapShortComplex.map S.v₀₁
  v₁₂ := H.mapShortComplex.map S.v₁₂
  v₂₃ := H.mapShortComplex.map S.v₂₃
  w₀₂ := by
    apply ShortComplex.Hom.ext
    · change H.map S.v₀₁.τ₁ ≫ H.map S.v₁₂.τ₁ = 0
      rw [← H.map_comp, S.w₀₂_τ₁, H.map_zero]
    · change H.map S.v₀₁.τ₂ ≫ H.map S.v₁₂.τ₂ = 0
      rw [← H.map_comp, S.w₀₂_τ₂, H.map_zero]
    · change H.map S.v₀₁.τ₃ ≫ H.map S.v₁₂.τ₃ = 0
      rw [← H.map_comp, S.w₀₂_τ₃, H.map_zero]
  w₁₃ := by
    apply ShortComplex.Hom.ext
    · change H.map S.v₁₂.τ₁ ≫ H.map S.v₂₃.τ₁ = 0
      rw [← H.map_comp, S.w₁₃_τ₁, H.map_zero]
    · change H.map S.v₁₂.τ₂ ≫ H.map S.v₂₃.τ₂ = 0
      rw [← H.map_comp, S.w₁₃_τ₂, H.map_zero]
    · change H.map S.v₁₂.τ₃ ≫ H.map S.v₂₃.τ₃ = 0
      rw [← H.map_comp, S.w₁₃_τ₃, H.map_zero]
  h₀ := by
    apply ShortComplex.isLimitOfIsLimitπ
    · refine (KernelFork.isLimitMapConeEquiv _ π₁).symm ?_
      exact isLimitForkMapOfIsLimit' H S.w₀₂_τ₁ S.h₀τ₁
    · refine (KernelFork.isLimitMapConeEquiv _ π₂).symm ?_
      exact isLimitForkMapOfIsLimit' H S.w₀₂_τ₂ S.h₀τ₂
    · refine (KernelFork.isLimitMapConeEquiv _ π₃).symm ?_
      exact isLimitForkMapOfIsLimit' H S.w₀₂_τ₃ S.h₀τ₃
  h₃ := by
    apply ShortComplex.isColimitOfIsColimitπ
    · refine (CokernelCofork.isColimitMapCoconeEquiv _ π₁).symm ?_
      exact isColimitCoforkMapOfIsColimit' H S.w₁₃_τ₁ S.h₃τ₁
    · refine (CokernelCofork.isColimitMapCoconeEquiv _ π₂).symm ?_
      exact isColimitCoforkMapOfIsColimit' H S.w₁₃_τ₂ S.h₃τ₂
    · refine (CokernelCofork.isColimitMapCoconeEquiv _ π₃).symm ?_
      exact isColimitCoforkMapOfIsColimit' H S.w₁₃_τ₃ S.h₃τ₃
  L₁_exact := S.L₁_exact.map H
  epi_L₁_g := by change Epi (H.map S.L₁.g); infer_instance
  L₂_exact := S.L₂_exact.map H
  mono_L₂_f := by change Mono (H.map S.L₂.f); infer_instance

/-- The native positive pullback specification determines the exact image of ORIGINAL δ. -/
@[reassoc]
theorem mapExact_δ (S : SnakeInput C) : H.map S.δ = (mapExact H S).δ := by
  apply (cancel_epi (H.map (pullback.snd S.L₁.g S.v₀₁.τ₃))).1
  have h₂ : H.map (pullback.fst S.L₁.g S.v₀₁.τ₃) ≫ (mapExact H S).L₁.g =
      H.map (pullback.snd S.L₁.g S.v₀₁.τ₃) ≫ (mapExact H S).v₀₁.τ₃ := by
    change H.map (pullback.fst S.L₁.g S.v₀₁.τ₃) ≫ H.map S.L₁.g =
      H.map (pullback.snd S.L₁.g S.v₀₁.τ₃) ≫ H.map S.v₀₁.τ₃
    rw [← H.map_comp, ← H.map_comp, pullback.condition]
  have h₁ : H.map S.φ₁ ≫ (mapExact H S).L₂.f =
      H.map (pullback.fst S.L₁.g S.v₀₁.τ₃) ≫ (mapExact H S).v₁₂.τ₂ := by
    change H.map S.φ₁ ≫ H.map S.L₂.f =
      H.map (pullback.fst S.L₁.g S.v₀₁.τ₃) ≫ H.map S.v₁₂.τ₂
    rw [← H.map_comp, ← H.map_comp, S.φ₁_L₂_f] <;> rfl
  have hδ := (mapExact H S).δ_eq
    (H.map (pullback.snd S.L₁.g S.v₀₁.τ₃))
    (H.map (pullback.fst S.L₁.g S.v₀₁.τ₃)) (H.map S.φ₁) h₂ h₁
  change H.map (pullback.snd S.L₁.g S.v₀₁.τ₃) ≫ (mapExact H S).δ =
    H.map S.φ₁ ≫ H.map S.v₂₃.τ₁ at hδ
  calc
    H.map (pullback.snd S.L₁.g S.v₀₁.τ₃) ≫ H.map S.δ =
        H.map (pullback.snd S.L₁.g S.v₀₁.τ₃ ≫ S.δ) := (H.map_comp _ _).symm
    _ = H.map (S.φ₁ ≫ S.v₂₃.τ₁) := congrArg H.map S.snd_δ
    _ = H.map S.φ₁ ≫ H.map S.v₂₃.τ₁ := H.map_comp _ _
    _ = H.map (pullback.snd S.L₁.g S.v₀₁.τ₃) ≫ (mapExact H S).δ := hδ.symm

end CategoryTheory.ShortComplex.SnakeInput
