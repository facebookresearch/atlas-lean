/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.SpectralObject.Basic

/-!
# Projecting an actual spectral-object boundary

Factorization of the first index arrow projects its boundary into the
smaller interval. The source interval is retained identically. This is the
native connecting-map naturality square with its original index maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.ComposableArrows

universe u v w

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I]
  (X : SpectralObject C I)

/-- The actual quotient-interval map associated to a factorization of
the first arrow. -/
def boundaryTargetProjection {a b j : I} (u : a ⟶ b) (f : b ⟶ j) :
    mk₁ (u ≫ f) ⟶ mk₁ f :=
  homMk₁ u (𝟙 _) (by
    change (u ≫ f) ≫ 𝟙 j = u ≫ f
    exact Category.comp_id _)

/-- Projecting the boundary along its actual first-arrow factorization
retains the source interval and the native connecting-map sign. -/
@[reassoc]
theorem δ_comp_boundaryTargetProjection {a b j k : I}
    (u : a ⟶ b) (f : b ⟶ j) (g : j ⟶ k)
    (n n' : ℤ) (hn : n + 1 = n') :
    X.δ (u ≫ f) g n n' hn ≫
        (X.H n').map (boundaryTargetProjection u f) =
      X.δ f g n n' hn := by
  have h := X.δ_naturality (u ≫ f) g f g
    (boundaryTargetProjection u f) (𝟙 _) n n' rfl hn
  simpa only [Functor.map_id, Category.id_comp] using h.symm

end CategoryTheory.Abelian.SpectralObject
