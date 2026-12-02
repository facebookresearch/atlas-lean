/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentOrdinalFace
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentCompositionFace

/-!
# Composition and omitted-vertex faces under order embeddings

An order embedding between linear orders sends path subsets to their direct images. It preserves
union composition, the face containing a chosen middle vertex, and the face omitting a chosen
vertex. The positive-face product isomorphisms commute with these direct-image maps.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.FacesNaturality
open CompositionFace OrderEmbeddingFace
variable {J K : Type u} [LinearOrder J] [LinearOrder K] (e : J ↪o K) (i j k : J)

/-- Direct image along an order embedding sends the positive j-face to the positive e(j)-face. -/
def positiveMap : (positive i j k : SSet.{u}) ⟶ positive (e i) (e j) (e k) where
  app q := ↾fun p => ⟨(imageMap e i k).app q p.val, fun t => ⟨j, p.property t, rfl⟩⟩
  naturality q r f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact congr($((imageMap e i k).naturality f) p.val)

/-- Including the positive-face direct image agrees with direct image after inclusion. -/
theorem positiveMap_ι : positiveMap e i j k ≫ (positive (e i) (e j) (e k)).ι =
    (positive i j k).ι ≫ imageMap e i k := rfl

/-- Direct image along an order embedding preserves union composition. -/
theorem imageMap_composition :
    CompositionFace.composition i j k ≫ imageMap e i k =
      (imageMap e i j ⊗ₘ imageMap e j k) ≫ CompositionFace.composition (e i) (e j) (e k) :=
  (SimplicialThickening.functor e.toOrderHom).map_comp (.mk i) (.mk j) (.mk k)

/-- The positive-face product isomorphism is natural under order embeddings on both interval
factors.
-/
theorem positiveIso_naturality :
    (positiveIso i j k).hom ≫ positiveMap e i j k =
      (imageMap e i j ⊗ₘ imageMap e j k) ≫ (positiveIso (e i) (e j) (e k)).hom := by
  apply (cancel_mono (positive (e i) (e j) (e k)).ι).mp
  rw [Category.assoc, positiveMap_ι, ← Category.assoc, positiveIso_composition,
    Category.assoc, positiveIso_composition]
  exact imageMap_composition e i j k

/-- Direct image along an order embedding sends chains omitting j to chains omitting e(j). -/
def negativeMap : (HomBoxDecomposition.negative i j k : SSet.{u}) ⟶
    HomBoxDecomposition.negative (e i) (e j) (e k) where
  app q := ↾fun p => ⟨(imageMap e i k).app q p.val, fun t h => by
    obtain ⟨x, hx, he⟩ := h
    have hxy : x = j := e.injective he
    subst x
    exact p.property t hx⟩
  naturality q r f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact congr($((imageMap e i k).naturality f) p.val)

/-- Including the negative-face direct image agrees with direct image after inclusion. -/
theorem negativeMap_ι : negativeMap e i j k ≫ (HomBoxDecomposition.negative (e i) (e j) (e k)).ι =
    (HomBoxDecomposition.negative i j k).ι ≫ imageMap e i k := rfl

end CategoryTheory.CoherentRealization.FacesNaturality
