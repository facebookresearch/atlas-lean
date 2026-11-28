/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.ShortComplex.SnakeLemmaFunctor
import Mathlib.Algebra.Category.ModuleCat.Ulift
meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero snake boundary under a universe lift

The two exact rows are 0 → ℤ → ℤ and ℤ → ℤ → 0, with identity row maps.
The middle vertical map is multiplication by two and the other vertical maps
are zero. Their kernel and cokernel rows give the snake boundary ℤ → ℤ,
which sends 1 to 2. The exact module functor from carrier world zero to
carrier world one retains this value. Its native pullback comparison also
retains the diagonal generator of the snake construction.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open scoped ZeroObject

noncomputable section

namespace SnakeExactFunctorTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev O : C := 0
private def double : Z ⟶ Z := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)

private lemma double_mono : Mono double := by
  apply (ModuleCat.mono_iff_injective double).2
  change Function.Injective (fun x : ℤ => (2 : ℤ) * x)
  intro x y h
  change (2 : ℤ) * x = (2 : ℤ) * y at h
  omega

private abbrev upper : ShortComplex C :=
  ShortComplex.mk (0 : O ⟶ Z) (𝟙 Z) (by simp)

private abbrev lower : ShortComplex C :=
  ShortComplex.mk (𝟙 Z) (0 : Z ⟶ O) (by simp)

private abbrev kernelRow : ShortComplex C :=
  ShortComplex.mk (0 : O ⟶ O) (0 : O ⟶ Z) (by simp)

private abbrev cokernelRow : ShortComplex C :=
  ShortComplex.mk (cokernel.π double) (0 : cokernel double ⟶ O) (by simp)

private abbrev vertical : upper ⟶ lower where
  τ₁ := 0
  τ₂ := double
  τ₃ := 0
  comm₁₂ := by simp
  comm₂₃ := by simp

private abbrev includeKernel : kernelRow ⟶ upper where
  τ₁ := 𝟙 O
  τ₂ := 0
  τ₃ := 𝟙 Z
  comm₁₂ := by simp
  comm₂₃ := by simp

private abbrev projectCokernel : lower ⟶ cokernelRow where
  τ₁ := 𝟙 Z
  τ₂ := cokernel.π double
  τ₃ := 𝟙 O
  comm₁₂ := by simp
  comm₂₃ := by simp

private abbrev snake : SnakeInput C where
  L₀ := kernelRow
  L₁ := upper
  L₂ := lower
  L₃ := cokernelRow
  v₀₁ := includeKernel
  v₁₂ := vertical
  v₂₃ := projectCokernel
  w₀₂ := by
    apply ShortComplex.hom_ext <;> simp
  w₁₃ := by
    apply ShortComplex.hom_ext <;> simp
  h₀ :=
    ShortComplex.isLimitOfIsLimitπ _
      ((KernelFork.isLimitMapConeEquiv _ _).symm
        (KernelFork.IsLimit.ofId (0 : O ⟶ Z) rfl))
      ((KernelFork.isLimitMapConeEquiv _ _).symm
        (KernelFork.IsLimit.ofMonoOfIsZero
          (KernelFork.ofι (0 : O ⟶ Z) (by simp))
          double_mono (isZero_zero C)))
      ((KernelFork.isLimitMapConeEquiv _ _).symm
        (KernelFork.IsLimit.ofId (0 : Z ⟶ O) rfl))
  h₃ :=
    ShortComplex.isColimitOfIsColimitπ _
      ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm
        (CokernelCofork.IsColimit.ofId (0 : O ⟶ Z) rfl))
      ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm
        (cokernelIsCokernel double))
      ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm
        (CokernelCofork.IsColimit.ofId (0 : Z ⟶ O) rfl))
  L₁_exact := (upper.exact_iff_mono rfl).2 inferInstance
  epi_L₁_g := inferInstance
  L₂_exact := (lower.exact_iff_epi rfl).2 inferInstance
  mono_L₂_f := inferInstance

private lemma snake_delta : snake.δ = double := by
  have h := snake.δ_eq (𝟙 Z) (𝟙 Z) double (by simp) (by simp)
  simpa only [Category.id_comp, Category.comp_id] using h

/-- The original connecting morphism has the positive, nonzero value 2. -/
example : snake.δ.hom (1 : ℤ) = (2 : ℤ) := by
  rw [snake_delta]
  rfl

/-- This snake boundary is not the zero morphism. -/
example : snake.δ ≠ 0 := by
  intro h
  have hx := congrArg (fun f : Z ⟶ Z => (show ℤ from f.hom (1 : ℤ))) h
  rw [snake_delta] at hx
  change (2 : ℤ) = 0 at hx
  exact (by decide : (2 : ℤ) ≠ 0) hx

/-- The connecting map also differs from the identity. -/
example : snake.δ ≠ 𝟙 Z := by
  intro h
  have hx := congrArg (fun f : Z ⟶ Z => (show ℤ from f.hom (1 : ℤ))) h
  rw [snake_delta] at hx
  change (2 : ℤ) = 1 at hx
  exact (by decide : (2 : ℤ) ≠ 1) hx

private abbrev lift : C ⥤ ModuleCat.{1} ℤ := ModuleCat.uliftFunctor.{1, 0} ℤ

/-- The actual image snake uses the image of the proved connecting morphism. -/
example : (snake.mapExactFunctor lift).δ = lift.map snake.δ :=
  snake.mapExactFunctor_δ lift

/-- A lifted integer unit has lifted boundary two, at carrier height one. -/
example : ((snake.mapExactFunctor lift).δ).hom (ULift.up (1 : ℤ)) =
    ULift.up (2 : ℤ) := by
  rw [snake.mapExactFunctor_δ, snake_delta]
  rfl

/-- The transported connecting morphism is nonzero. -/
example : (snake.mapExactFunctor lift).δ ≠ 0 := by
  intro h
  have hx := congrArg
    (fun f : lift.obj Z ⟶ lift.obj Z => (f.hom (ULift.up (1 : ℤ))).down) h
  rw [snake.mapExactFunctor_δ, snake_delta] at hx
  change (2 : ℤ) = 0 at hx
  exact (by decide : (2 : ℤ) ≠ 0) hx

private def diagonal : Z ⟶ snake.P :=
  pullback.lift (𝟙 Z) (𝟙 Z) (by simp)

/-- The diagonal generator has snake boundary twice the integer unit. -/
example : diagonal ≫ pullback.snd snake.L₁.g snake.v₀₁.τ₃ ≫ snake.δ = double := by
  simp only [diagonal, pullback.lift_snd_assoc, snake_delta, Category.id_comp]

/-- The native pullback comparison carries the lifted diagonal to its lifted second projection. -/
example : lift.map diagonal ≫ pullbackComparison lift snake.L₁.g snake.v₀₁.τ₃ ≫
    pullback.snd (lift.map snake.L₁.g) (lift.map snake.v₀₁.τ₃) = lift.map (𝟙 Z) := by
  rw [pullbackComparison_comp_snd, ← lift.map_comp]
  simp only [diagonal, pullback.lift_snd]

end SnakeExactFunctorTests
