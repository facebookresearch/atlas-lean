/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialProductExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Native Snake input of the ORIGINAL sequential product differences

The horizontal row is the product of an original short exact sequence of towers.
Exact countable products earn its short exactness. The vertical endomorphism
has the three original identity-minus-shift differences as components. Its
CHOSEN kernel and cokernel in ShortComplex supply the native Snake input.
No limit-exactness, derived-limit identification or connecting-map formula is
assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- The native product row uses all three ORIGINAL products and original product maps. -/
abbrev sequentialProductRow (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C :=
  S.map sequentialProductFunctor

/-- The three ORIGINAL differences form the actual vertical short-complex endomorphism. -/
def sequentialProductDifferenceMap (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    sequentialProductRow S ⟶ sequentialProductRow S where
  τ₁ := sequentialDifference S.X₁
  τ₂ := sequentialDifference S.X₂
  τ₃ := sequentialDifference S.X₃
  comm₁₂ := (sequentialDifference_naturality S.f).symm
  comm₂₃ := (sequentialDifference_naturality S.g).symm

@[simp]
theorem sequentialProductDifferenceMap_τ₁ (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    (sequentialProductDifferenceMap S).τ₁ = sequentialDifference S.X₁ := rfl

@[simp]
theorem sequentialProductDifferenceMap_τ₂ (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    (sequentialProductDifferenceMap S).τ₂ = sequentialDifference S.X₂ := rfl

@[simp]
theorem sequentialProductDifferenceMap_τ₃ (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    (sequentialProductDifferenceMap S).τ₃ = sequentialDifference S.X₃ := rfl

section ExactProducts

variable [HasExactLimitsOfShape (Discrete ℕ) C]

/-- Native chosen kernel/cokernel data and EARNED product rows give the original Snake input. -/
def sequentialRoosSnakeInput (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    ShortComplex.SnakeInput C where
  L₀ := kernel (sequentialProductDifferenceMap S)
  L₁ := sequentialProductRow S
  L₂ := sequentialProductRow S
  L₃ := cokernel (sequentialProductDifferenceMap S)
  v₀₁ := kernel.ι (sequentialProductDifferenceMap S)
  v₁₂ := sequentialProductDifferenceMap S
  v₂₃ := cokernel.π (sequentialProductDifferenceMap S)
  w₀₂ := kernel.condition (sequentialProductDifferenceMap S)
  w₁₃ := cokernel.condition (sequentialProductDifferenceMap S)
  h₀ := kernelIsKernel (sequentialProductDifferenceMap S)
  h₃ := cokernelIsCokernel (sequentialProductDifferenceMap S)
  L₁_exact := (sequentialProduct_shortExact S hS).exact
  epi_L₁_g := (sequentialProduct_shortExact S hS).epi_g
  L₂_exact := (sequentialProduct_shortExact S hS).exact
  mono_L₂_f := (sequentialProduct_shortExact S hS).mono_f

end ExactProducts

end CategoryTheory.Limits
