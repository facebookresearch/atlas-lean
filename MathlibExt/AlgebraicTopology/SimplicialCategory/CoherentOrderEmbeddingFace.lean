/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentMappingCube

/-!
# Path faces defined by order embeddings

An order embedding e between linear orders sends interval paths to direct-image subsets. Its
path nerve is isomorphic to the subcomplex of target path chains lying in the range of e. The
inverse takes preimages, and the forward map followed by inclusion is the enriched path
direct-image map.
-/

noncomputable section
universe u
open CategoryTheory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.OrderEmbeddingFace
variable {J K : Type u} [LinearOrder J] [LinearOrder K] (e : J ↪o K) (i j : J)

private instance (a b : SimplicialThickening.Path i j) : Subsingleton (a ⟶ b) where
  allEq f g := by
    apply InducedCategory.Hom.ext
    exact Subsingleton.elim _ _

/-- The simplicial direct-image map on interval path nerves induced by e. -/
def imageMap : nerve (SimplicialThickening.Path i j) ⟶
    nerve (SimplicialThickening.Path (e i) (e j)) :=
  nerveMap (SimplicialThickening.functorMap e.toOrderHom (.mk i) (.mk j))

/-- The subcomplex of target path chains whose vertex subsets lie in the range of e. -/
def imageFace : (nerve (SimplicialThickening.Path (e i) (e j))).Subcomplex where
  obj q := {p | ∀ t, (p.obj t).I ⊆ Set.range e}
  map f p hp := by
    intro t
    exact hp (f.unop.toOrderHom t)

variable {e i j}

/-- Take the preimage of a target path under the order embedding e. -/
def preimagePath (p : SimplicialThickening.Path (e i) (e j)) : SimplicialThickening.Path i j where
  I := e ⁻¹' p.I
  left := p.left
  right := p.right
  left_le t ht := e.le_iff_le.mp (p.left_le (e t) ht)
  le_right t ht := e.le_iff_le.mp (p.le_right (e t) ht)

/-- The preimage of the direct image of a source path is the source path. -/
theorem preimage_image (p : SimplicialThickening.Path i j) :
    preimagePath ((SimplicialThickening.functorMap e.toOrderHom (.mk i) (.mk j)).obj p) = p := by
  apply SimplicialThickening.Path.ext
  ext t
  constructor
  · rintro ⟨s, hs, he⟩
    have h : s = t := e.injective he
    simpa only [h] using hs
  · intro ht
    exact ⟨t, ht, rfl⟩

/-- If a target path lies in the range of e, the direct image of its preimage is that target path.
-/
theorem image_preimage (p : SimplicialThickening.Path (e i) (e j)) (hp : p.I ⊆ Set.range e) :
    (SimplicialThickening.functorMap e.toOrderHom (.mk i) (.mk j)).obj (preimagePath p) = p := by
  apply SimplicialThickening.Path.ext
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact hs
  · intro ht
    obtain ⟨s, rfl⟩ := hp ht
    exact ⟨s, ht, rfl⟩

variable (e i j)

/-- Take path preimages at every vertex of a chain in the image-face subcomplex. -/
def preimageChain {q : SimplexCategoryᵒᵖ} (p : (imageFace e i j : SSet.{u}).obj q) :
    (nerve (SimplicialThickening.Path i j)).obj q where
  obj t := preimagePath (p.val.obj t)
  map f := ⟨homOfLE (fun t ht => (p.val.map f).hom.down.down ht)⟩

/-- Direct image on path nerves, with codomain restricted to the image-face subcomplex. -/
def toFace : nerve (SimplicialThickening.Path i j) ⟶ imageFace e i j where
  app q := ↾fun p => ⟨(imageMap e i j).app q p, fun t x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, rfl⟩⟩
  naturality q r f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact congr($((imageMap e i j).naturality f) p)

/-- The simplicial path-preimage map from the image-face subcomplex. -/
def fromFace : (imageFace e i j : SSet.{u}) ⟶ nerve (SimplicialThickening.Path i j) where
  app q := ↾fun p => preimageChain e i j p
  naturality q r f := by
    apply ConcreteCategory.hom_ext
    intro p
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y g
    exact Subsingleton.elim _ _

/-- Direct image and preimage give an isomorphism onto the path image-face subcomplex. -/
def faceIso : nerve (SimplicialThickening.Path i j) ≅ imageFace e i j where
  hom := toFace e i j
  inv := fromFace e i j
  hom_inv_id := by
    apply SSet.hom_ext
    intro q
    apply ConcreteCategory.hom_ext
    intro p
    refine CategoryTheory.Functor.ext (fun t => preimage_image (e := e) (p.obj t)) ?_
    intro x y f
    exact Subsingleton.elim _ _
  inv_hom_id := by
    apply SSet.hom_ext
    intro q
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    refine CategoryTheory.Functor.ext (fun t => image_preimage (p.val.obj t) (p.property t)) ?_
    intro x y f
    apply InducedCategory.Hom.ext
    exact Subsingleton.elim _ _

/-- The image-face isomorphism followed by inclusion is the path direct-image map. -/
theorem faceIso_imageMap : (faceIso e i j).hom ≫ (imageFace e i j).ι = imageMap e i j := rfl

end CategoryTheory.CoherentRealization.OrderEmbeddingFace
