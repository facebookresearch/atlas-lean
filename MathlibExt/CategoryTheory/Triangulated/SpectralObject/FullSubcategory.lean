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
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Spectral objects in a full triangulated subcategory

A spectral object whose interval objects satisfy a triangulated object property
has a canonical lift to the corresponding full subcategory. The lift retains
the interval maps and connecting morphisms, using the inclusion's shift
comparison. Its distinguished triangles are the original ambient triangles.
-/

@[expose] public section

namespace CategoryTheory.Triangulated.SpectralObject

open Category Limits Pretriangulated ComposableArrows

variable {C ι : Type*} [Category* C] [Category* ι]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

variable (X : SpectralObject C ι) (P : ObjectProperty C) [P.IsTriangulated]
  (hX : ∀ D, P (X.ω₁.obj D))

/-- Lift the interval objects and their distinguished connecting triangles
through the full subcategory determined by `P`. -/
noncomputable def liftFullSubcategory : SpectralObject P.FullSubcategory ι where
  ω₁ := P.lift X.ω₁ hX
  δ' :=
    { app D := P.fullyFaithfulι.preimage
        (X.δ'.app D ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app
          ((P.lift X.ω₁ hX).obj ((functorArrows ι 0 1 2).obj D)))
      naturality D D' f := by
        apply P.ι.map_injective
        simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage]
        change X.ω₁.map ((functorArrows ι 1 2 2).map f) ≫
            (X.δ'.app D' ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app
              ((P.lift X.ω₁ hX).obj ((functorArrows ι 0 1 2).obj D'))) =
          (X.δ'.app D ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app
            ((P.lift X.ω₁ hX).obj ((functorArrows ι 0 1 2).obj D))) ≫
              P.ι.map (((P.lift X.ω₁ hX).map
                ((functorArrows ι 0 1 2).map f))⟦(1 : ℤ)⟧')
        rw [Category.assoc, ← P.ι.commShiftIso_inv_naturality]
        simpa only [Category.assoc] using
          congrArg (fun k => k ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app
            ((P.lift X.ω₁ hX).obj ((functorArrows ι 0 1 2).obj D')))
              (X.δ'.naturality f) }
  distinguished' D := by
    change Triangle.mk
      (X.ω₁.map ((mapFunctorArrows ι 0 1 0 2 2).app D))
      (X.ω₁.map ((mapFunctorArrows ι 0 2 1 2 2).app D))
      (P.ι.map (P.fullyFaithfulι.preimage
        (X.δ'.app D ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app
          ((P.lift X.ω₁ hX).obj ((functorArrows ι 0 1 2).obj D)))) ≫
        (P.ι.commShiftIso (1 : ℤ)).hom.app
          ((P.lift X.ω₁ hX).obj ((functorArrows ι 0 1 2).obj D))) ∈ distTriang C
    simpa only [Functor.FullyFaithful.map_preimage, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id] using X.distinguished' D

/-- The inclusion of the lifted interval functor is the original interval
functor, with identity components. -/
noncomputable def liftFullSubcategoryIntervalsIso :
    (X.liftFullSubcategory P hX).ω₁ ⋙ P.ι ≅ X.ω₁ :=
  P.liftCompιIso X.ω₁ hX

/-- The inclusion and its shift comparison recover the original connecting
morphism of the spectral object. -/
@[reassoc]
lemma liftFullSubcategory_δ {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) :
    P.ι.map ((X.liftFullSubcategory P hX).δ f g) ≫
        (P.ι.commShiftIso (1 : ℤ)).hom.app
          ((X.liftFullSubcategory P hX).ω₁.obj (mk₁ f)) = X.δ f g := by
  dsimp only [δ, liftFullSubcategory]
  simp only [Functor.FullyFaithful.map_preimage, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

variable {X} {Y : SpectralObject C ι}

/-- A morphism of ambient spectral objects lifts whenever both interval
families lie in the same full triangulated subcategory. -/
noncomputable def liftFullSubcategoryMap (φ : X ⟶ Y)
    (hY : ∀ D, P (Y.ω₁.obj D)) :
    X.liftFullSubcategory P hX ⟶ Y.liftFullSubcategory P hY where
  hom :=
    { app D := P.fullyFaithfulι.preimage (φ.hom.app D)
      naturality D D' f := by
        apply P.ι.map_injective
        simpa only [Functor.map_comp, Functor.FullyFaithful.map_preimage] using
          φ.hom.naturality f }
  comm f g := by
    apply P.ι.map_injective
    rw [← cancel_mono ((P.ι.commShiftIso (1 : ℤ)).hom.app
      ((Y.liftFullSubcategory P hY).ω₁.obj (mk₁ f)))]
    dsimp only [δ, liftFullSubcategory]
    simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage, Category.assoc]
    rw [P.ι.commShiftIso_hom_naturality]
    simpa only [Functor.FullyFaithful.map_preimage, Category.assoc,
      Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc, Category.comp_id] using φ.comm f g

/-- The lifted morphism has exactly the original interval component after
applying the inclusion. -/
@[simp]
lemma liftFullSubcategoryMap_hom_app (φ : X ⟶ Y)
    (hY : ∀ D, P (Y.ω₁.obj D)) (D : ComposableArrows ι 1) :
    P.ι.map ((liftFullSubcategoryMap P hX φ hY).hom.app D) = φ.hom.app D :=
  P.fullyFaithfulι.map_preimage _

variable {J : Type*} [Category* J]

/-- A functorial family of spectral objects lifts to the full subcategory
when all of its interval objects satisfy `P`. -/
noncomputable def liftFullSubcategoryFunctor (G : J ⥤ SpectralObject C ι)
    (hG : ∀ j D, P ((G.obj j).ω₁.obj D)) :
    J ⥤ SpectralObject P.FullSubcategory ι where
  obj j := (G.obj j).liftFullSubcategory P (hG j)
  map {j k} f := liftFullSubcategoryMap P (hG j) (G.map f) (hG k)
  map_id j := by
    apply hom_ext
    apply NatTrans.ext
    funext D
    apply P.ι.map_injective
    simp [liftFullSubcategoryMap]
  map_comp f g := by
    apply hom_ext
    apply NatTrans.ext
    funext D
    apply P.ι.map_injective
    simp [liftFullSubcategoryMap]

end CategoryTheory.Triangulated.SpectralObject
