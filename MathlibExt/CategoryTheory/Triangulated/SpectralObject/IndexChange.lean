/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Triangulated.SpectralObject

/-!
# Functorial restriction of triangulated spectral objects

The native restriction of a spectral object along an index functor extends to
morphisms and to a functor between categories of spectral objects. The maps
retain the native connecting morphisms and index-comparison isomorphisms.
-/

@[expose] public section

namespace CategoryTheory.Triangulated.SpectralObject

open Category Limits ComposableArrows

variable {C ι ι' : Type*} [Category* C] [Category* ι] [Category* ι']
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  {X Y : SpectralObject C ι}

/-- The connecting square of a morphism of spectral objects also holds on
an arbitrary diagram of two composable arrows. -/
@[reassoc]
lemma Hom.comm' (φ : X ⟶ Y) (D : ComposableArrows ι 2) :
    X.δ'.app D ≫ (φ.hom.app ((functorArrows ι 0 1 2).obj D))⟦(1 : ℤ)⟧' =
      φ.hom.app ((functorArrows ι 1 2 2).obj D) ≫ Y.δ'.app D := by
  obtain ⟨_, _, _, f, g, rfl⟩ := mk₂_surjective D
  exact φ.comm f g

/-- Restrict a morphism of spectral objects along the same index functor
as the native restriction of its source and target. -/
noncomputable def precompMap (F : ι' ⥤ ι) (φ : X ⟶ Y) :
    X.precomp F ⟶ Y.precomp F where
  hom := Functor.whiskerLeft (F.mapComposableArrows 1) φ.hom
  comm f g := by
    dsimp only [precomp, δ, Functor.whiskerLeft]
    simp only [Category.assoc]
    rw [← Functor.map_comp, φ.hom.naturality, Functor.map_comp,
      φ.comm'_assoc, φ.hom.naturality_assoc]

/-- Restriction of triangulated spectral objects along an index functor,
including its action on morphisms. -/
noncomputable def precompFunctor (F : ι' ⥤ ι) :
    SpectralObject C ι ⥤ SpectralObject C ι' where
  obj X := X.precomp F
  map φ := precompMap F φ
  map_id X := by
    apply hom_ext
    apply NatTrans.ext
    funext D
    simp [precompMap]
  map_comp φ ψ := by
    apply hom_ext
    apply NatTrans.ext
    funext D
    simp [precompMap]

end CategoryTheory.Triangulated.SpectralObject
