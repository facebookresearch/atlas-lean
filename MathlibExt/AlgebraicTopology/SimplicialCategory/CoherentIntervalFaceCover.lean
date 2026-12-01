/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentOrdinalFace

/-!
# Interval coverage and path-nerve isomorphisms

For an order embedding e between linear orders, coverage of the whole interval [e(a), e(b)]
makes the image-face subcomplex the entire target path nerve. Direct image then gives a
path-nerve isomorphism. An ordinal face satisfies this coverage whenever its omitted vertex lies
strictly outside the endpoint interval.
-/

noncomputable section
universe u
open CategoryTheory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.IntervalFaceCover
variable {J K : Type u} [LinearOrder J] [LinearOrder K]
  (e : J ↪o K) (a b : J)

/-- If every vertex between e(a) and e(b) lies in the range of e, the path image face is the entire
target nerve.
-/
theorem imageFace_eq_top (h : ∀ x : K, e a ≤ x → x ≤ e b → x ∈ Set.range e) :
    OrderEmbeddingFace.imageFace e a b = ⊤ := by
  apply Subfunctor.ext
  funext q
  ext p
  constructor
  · intro _
    trivial
  · intro _ t x hx
    exact h x ((p.obj t).left_le x hx) ((p.obj t).le_right x hx)

/-- Interval coverage gives an isomorphism between the source and target endpoint path nerves. -/
def wholeHomIso (h : ∀ x : K, e a ≤ x → x ≤ e b → x ∈ Set.range e) :
    nerve (SimplicialThickening.Path a b) ≅ nerve (SimplicialThickening.Path (e a) (e b)) :=
  OrderEmbeddingFace.faceIso e a b ≪≫
    SSet.Subcomplex.eqToIso (imageFace_eq_top e a b h) ≪≫
      SSet.Subcomplex.topIso _

/-- Under interval coverage, the forward path-nerve isomorphism is direct image along e. -/
theorem wholeHomIso_hom (h : ∀ x : K, e a ≤ x → x ≤ e b → x ∈ Set.range e) :
    (wholeHomIso e a b h).hom = OrderEmbeddingFace.imageMap e a b := by
  change (OrderEmbeddingFace.faceIso e a b).hom ≫ (OrderEmbeddingFace.imageFace e a b).ι = _
  exact OrderEmbeddingFace.faceIso_imageMap e a b

variable {n : ℕ} (t : Fin (n + 2)) (i j : ULift.{u} (Fin (n + 1)))

/-- If the omitted ordinal vertex lies outside the interval, every vertex in the interval belongs to
the face embedding’s range.
-/
theorem ordinal_coverage
    (h : (ULift.up t : ULift.{u} (Fin (n + 2))) < (OrdinalFace.embedding t) i ∨
      (OrdinalFace.embedding t) j < ULift.up t)
    (x : ULift.{u} (Fin (n + 2)))
    (hi : (OrdinalFace.embedding t) i ≤ x) (hj : x ≤ (OrdinalFace.embedding t) j) :
    x ∈ Set.range (OrdinalFace.embedding t) := by
  apply (OrdinalFace.mem_range_embedding t x).mpr
  intro hx
  subst x
  rcases h with h | h
  · exact (not_lt_of_ge hi) h
  · exact (not_lt_of_ge hj) h

/-- An ordinal face omitting a vertex outside the interval induces an isomorphism of its path
nerves.
-/
def outsideIso
    (h : (ULift.up t : ULift.{u} (Fin (n + 2))) < (OrdinalFace.embedding t) i ∨
      (OrdinalFace.embedding t) j < ULift.up t) :
    nerve (SimplicialThickening.Path i j) ≅
      nerve (SimplicialThickening.Path ((OrdinalFace.embedding t) i) ((OrdinalFace.embedding
        t) j)) :=
  wholeHomIso (OrdinalFace.embedding t) i j (ordinal_coverage t i j h)

/-- The forward outside-interval isomorphism is the enriched Hom map of the ordinal face operator.
-/
theorem outsideIso_operator
    (h : (ULift.up t : ULift.{u} (Fin (n + 2))) < (OrdinalFace.embedding t) i ∨
      (OrdinalFace.embedding t) j < ULift.up t) :
    (outsideIso t i j h).hom =
      (SimplicialEnrichment.coherentSimplexMap (SimplexCategory.δ t)).map (.mk i) (.mk j) :=
  wholeHomIso_hom (OrdinalFace.embedding t) i j (ordinal_coverage t i j h)

end CategoryTheory.CoherentRealization.IntervalFaceCover
