/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelComparisonFunctorComposition

/-!
# Actual horizontal source/coefficient interchange of cokernel comparison chains

For τ:F→G and coefficient H:D→K, native cokernel maps for H of the
original τ square intertwine the F⋙H/G⋙H comparison chains. Original τ
naturality and native functor-composite normalization earn this square; no
coefficient exactness, preserved kernel or expected cokernel-model result is
assumed. The original source arrow, quotient maps and coefficient order remain.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD uK vK

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {K : Type uK} [Category.{vK} K] [HasZeroMorphisms K]
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (τ : F ⟶ G) (H : D ⥤ K) [H.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y) [HasCokernel f]
  [HasCokernel (F.map f)] [HasCokernel (G.map f)]
  [HasCokernel (H.map (F.map f))] [HasCokernel (H.map (G.map f))]

/-- **Actual horizontal coefficient transport preserves the native comparison chain square.**
For f,F,G,τ,H, the actual coefficient map whiskerRight(τ,H) supplies
native cokernel.map on H(Ff)→H(Gf). The original native comparison square
identifies that map followed by the G⋙H comparison with the F⋙H comparison
followed by H(τ_Q), without expected target cokernel preservation or Iso fields.

Source: derived here.
-/
@[reassoc] theorem cokernelComparison_whiskerRight :
    cokernel.map (H.map (F.map f)) (H.map (G.map f))
        (H.map (τ.app X)) (H.map (τ.app Y))
          (by rw [← H.map_comp, τ.naturality f, H.map_comp]) ≫
      cokernelComparison f (G ⋙ H) =
    cokernelComparison f (F ⋙ H) ≫ H.map (τ.app (cokernel f)) :=
  (cokernelComparison_natTrans (F ⋙ H) (G ⋙ H) (whiskerRight τ H) f).symm

end CategoryTheory.Limits.WeightedKernel
