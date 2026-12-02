/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentMappingCube

/-!
# Composition as a middle-vertex face

For i, j, k in a linear order, union of paths identifies the product of the path nerves for (i,
j) and (j, k) with the subcomplex of (i, k)-path chains containing j at every chain vertex. The
inverse intersects paths with the two subintervals. This includes coincident endpoints and
intervals whose path posets are empty.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.CompositionFace
variable {J : Type u} [LinearOrder J] (i j k : J)

private instance (a b : SimplicialThickening.Path i k) : Subsingleton (a ⟶ b) where
  allEq f g := by
    apply InducedCategory.Hom.ext
    exact Subsingleton.elim _ _

/-- The subcomplex of path chains from i to k containing j in every path. -/
def positive : (nerve (SimplicialThickening.Path i k)).Subcomplex where
  obj q := {p | ∀ t, j ∈ (p.obj t).I}
  map f p hp := by
    intro t
    exact hp (f.unop.toOrderHom t)

variable {i j k}

/-- For a path from i to k containing j, its restriction to the interval [i, j]. -/
def leftPath (p : SimplicialThickening.Path i k) (hp : j ∈ p.I) :
  SimplicialThickening.Path i j where
  I := p.I ∩ Set.Iic j
  left := ⟨p.left, p.left_le j hp⟩
  right := ⟨hp, le_rfl⟩
  left_le t ht := p.left_le t ht.1
  le_right _ ht := ht.2

/-- For a path from i to k containing j, its restriction to the interval [j, k]. -/
def rightPath (p : SimplicialThickening.Path i k) (hp : j ∈ p.I) :
  SimplicialThickening.Path j k where
  I := p.I ∩ Set.Ici j
  left := ⟨hp, le_rfl⟩
  right := ⟨p.right, p.le_right j hp⟩
  left_le _ ht := ht.2
  le_right t ht := p.le_right t ht.1

/-- Restricting the union of composable paths to [i, j] recovers the left path. -/
theorem left_union (p : SimplicialThickening.Path i j) (q : SimplicialThickening.Path j k) :
    leftPath ((SimplicialThickening.compFunctor (.mk i) (.mk j) (.mk k)).obj (p, q))
      (Or.inl p.right) = p := by
  apply SimplicialThickening.Path.ext
  ext t
  constructor
  · rintro ⟨ht | ht, hj⟩
    · exact ht
    · have h : t = j := le_antisymm hj (q.left_le t ht)
      simpa only [h] using p.right
  · intro ht
    exact ⟨Or.inl ht, p.le_right t ht⟩

/-- Restricting the union of composable paths to [j, k] recovers the right path. -/
theorem right_union (p : SimplicialThickening.Path i j) (q : SimplicialThickening.Path j k) :
    rightPath ((SimplicialThickening.compFunctor (.mk i) (.mk j) (.mk k)).obj (p, q))
      (Or.inl p.right) = q := by
  apply SimplicialThickening.Path.ext
  ext t
  constructor
  · rintro ⟨ht | ht, hj⟩
    · have h : t = j := le_antisymm (p.le_right t ht) hj
      simpa only [h] using q.left
    · exact ht
  · intro ht
    exact ⟨Or.inr ht, q.left_le t ht⟩

/-- A path containing j is the union of its two interval restrictions. -/
theorem union_split (p : SimplicialThickening.Path i k) (hp : j ∈ p.I) :
    (SimplicialThickening.compFunctor (.mk i) (.mk j) (.mk k)).obj (leftPath p hp,
      rightPath p hp) = p := by
  apply SimplicialThickening.Path.ext
  ext t
  constructor
  · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  · intro ht
    obtain hj | hj := le_total t j
    · exact Or.inl ⟨ht, hj⟩
    · exact Or.inr ⟨ht, hj⟩

variable (i j k)

/-- Restrict each path and inclusion in a positive-face chain to [i, j]. -/
def leftChain {q : SimplexCategoryᵒᵖ} (p : (positive i j k : SSet.{u}).obj q) :
    (nerve (SimplicialThickening.Path i j)).obj q where
  obj t := leftPath (p.val.obj t) (p.property t)
  map f := ⟨homOfLE (fun t ht => ⟨(p.val.map f).hom.down.down ht.1, ht.2⟩)⟩

/-- Restrict each path and inclusion in a positive-face chain to [j, k]. -/
def rightChain {q : SimplexCategoryᵒᵖ} (p : (positive i j k : SSet.{u}).obj q) :
    (nerve (SimplicialThickening.Path j k)).obj q where
  obj t := rightPath (p.val.obj t) (p.property t)
  map f := ⟨homOfLE (fun t ht => ⟨(p.val.map f).hom.down.down ht.1, ht.2⟩)⟩

/-- The simplicial composition map induced by union of paths. -/
def composition : nerve (SimplicialThickening.Path i j) ⊗ nerve (SimplicialThickening.Path j k) ⟶
    nerve (SimplicialThickening.Path i k) :=
  eComp SSet.{u} (C := SimplicialThickening J) (.mk i) (.mk j) (.mk k)

/-- Union of composable path chains, with codomain the face containing j. -/
def glue : nerve (SimplicialThickening.Path i j) ⊗ nerve (SimplicialThickening.Path j k)
  ⟶ positive i j k where
  app q := ↾fun p => ⟨(composition i j k).app q p, fun t => Or.inl (p.1.obj t).right⟩
  naturality q r f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact congr($((composition i j k).naturality f) p)

/-- Split a path chain containing j into its left and right interval chains. -/
def split : (positive i j k : SSet.{u}) ⟶
    nerve (SimplicialThickening.Path i j) ⊗ nerve (SimplicialThickening.Path j k) where
  app q := ↾fun p => (leftChain i j k p, rightChain i j k p)
  naturality q r f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Prod.ext
    · refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro x y g
      exact Subsingleton.elim _ _
    · refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro x y g
      exact Subsingleton.elim _ _

/-- Union and interval restriction give an isomorphism from the two path nerves to the face
containing j.
-/
def positiveIso : nerve (SimplicialThickening.Path i j) ⊗ nerve (SimplicialThickening.Path
  j k) ≅ positive i j k where
  hom := glue i j k
  inv := split i j k
  hom_inv_id := by
    apply SSet.hom_ext
    intro q
    apply ConcreteCategory.hom_ext
    intro p
    apply Prod.ext
    · refine CategoryTheory.Functor.ext (fun t => left_union (p.1.obj t) (p.2.obj t)) ?_
      intro x y g
      exact Subsingleton.elim _ _
    · refine CategoryTheory.Functor.ext (fun t => right_union (p.1.obj t) (p.2.obj t)) ?_
      intro x y g
      exact Subsingleton.elim _ _
  inv_hom_id := by
    apply SSet.hom_ext
    intro q
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    refine CategoryTheory.Functor.ext (fun t => union_split (p.val.obj t) (p.property t)) ?_
    intro x y g
    exact Subsingleton.elim _ _

/-- The forward positive-face isomorphism followed by inclusion is union composition. -/
theorem positiveIso_composition : (positiveIso i j k).hom ≫ (positive i j k).ι =
  composition i j k := rfl

end CategoryTheory.CoherentRealization.CompositionFace
