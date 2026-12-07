/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Triangulated.SpectralObject

/-!
# Maps between precomposed spectral objects
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

A natural transformation between index diagrams induces a map between
their precomposed spectral objects. The map on an interval is the
spectral-object functor applied to the two endpoint components. Its
connecting square is the original spectral object's naturality square.
-/

@[expose] public noncomputable section

universe uT vT uI vI uJ vJ

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Triangulated.SpectralObject

variable {T : Type uT} [Category.{vT} T] [HasZeroObject T] [Preadditive T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {I : Type uI} [Category.{vI} I] {J : Type uJ} [Category.{vJ} J]
  (X : SpectralObject T J) {F G : I ⥤ J}

/-- The map of spectral objects associated to a map of index diagrams. -/
def precompNatTrans (η : F ⟶ G) : X.precomp F ⟶ X.precomp G where
  hom := {
    app S := X.ω₁.map (Functor.whiskerLeft S η)
    naturality S S' f := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply X.ω₁.congr_map
      ext i
      exact η.naturality (f.app i) }
  comm f g := by
    let efF := F.mapComposableArrowsObjMk₁Iso f
    let efG := G.mapComposableArrowsObjMk₁Iso f
    let egF := F.mapComposableArrowsObjMk₁Iso g
    let egG := G.mapComposableArrowsObjMk₁Iso g
    let mf := Functor.whiskerLeft (mk₁ f) η
    let mg := Functor.whiskerLeft (mk₁ g) η
    let α := efF.inv ≫ mf ≫ efG.hom
    let β := egF.inv ≫ mg ≫ egG.hom
    have hab : α.app 1 = β.app 0 := by
      dsimp only [α, β, efF, efG, egF, egG, mf, mg]
      cat_disch
    have h := X.δ_naturality (G.map f) (G.map g) α β hab
    have h' := congrArg (fun a => X.ω₁.map egF.hom ≫ a ≫
      (X.ω₁.map efG.inv)⟦(1 : ℤ)⟧') h
    simpa [SpectralObject.precomp, SpectralObject.δ, α, β, mf, mg,
      efF, efG, egF, egG, Category.assoc, Functor.map_comp] using h'.symm

@[simp]
lemma precompNatTrans_hom_app (η : F ⟶ G) (S : ComposableArrows I 1) :
    (precompNatTrans X η).hom.app S = X.ω₁.map (Functor.whiskerLeft S η) := rfl

end CategoryTheory.Triangulated.SpectralObject
