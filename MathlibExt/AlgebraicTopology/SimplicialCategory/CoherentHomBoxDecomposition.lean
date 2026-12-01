/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHomOpenBox
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentCompositionFace

/-!
# Positive and negative faces of a path open box

For endpoints i ≤ j in a linear order and a distinguished interior vertex k, the path open box
is the union of all positive middle-vertex faces and all negative omitted-vertex faces other
than k. Membership says k occurs in every path, or another interior vertex occurs in all or none
of the paths.
-/

noncomputable section
universe u
open CategoryTheory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.HomBoxDecomposition
open IntervalHom HomBoxWords CubeCoordinates
variable {J : Type u} [LinearOrder J] {i j : J}

/-- The subcomplex of (i, j)-path chains omitting t from every path. -/
def negative (i t j : J) : (nerve (SimplicialThickening.Path i j)).Subcomplex where
  obj q := {p | ∀ a, t ∉ (p.obj a).I}
  map f p hp := by
    intro a
    exact hp (f.unop.toOrderHom a)

/-- For i ≤ j, open-box membership means that k occurs throughout the chain or another interior
vertex occurs throughout or nowhere.
-/
theorem mem_iff (hij : i ≤ j) (k : Interior i j) {q : SimplexCategoryᵒᵖ}
    (p : (nerve (SimplicialThickening.Path i j)).obj q) :
    p ∈ (HomOpenBox.subcomplex hij k).obj q ↔
      (∀ a, k.val ∈ (p.obj a).I) ∨
        ∃ t : CubeBoxes.Remaining k,
          (∀ a, t.val.val ∉ (p.obj a).I) ∨ (∀ a, t.val.val ∈ (p.obj a).I) :=
  HomOpenBox.mem_iff hij k p

/-- For i ≤ j, the k-open box is the union of all positive faces and the negative faces at vertices
other than k.
-/
theorem subcomplex_eq (hij : i ≤ j) (k : Interior i j) :
    HomOpenBox.subcomplex hij k =
      CompositionFace.positive i k.val j ⊔
        ⨆ t : CubeBoxes.Remaining k,
          negative i t.val.val j ⊔ CompositionFace.positive i t.val.val j := by
  apply Subfunctor.ext
  funext q
  ext p
  rw [mem_iff]
  simp only [Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union, Set.mem_iUnion]
  rfl

/-- For i ≤ j, every interior positive face lies in the distinguished open box. -/
theorem positive_le (hij : i ≤ j) (k t : Interior i j) :
    CompositionFace.positive i t.val j ≤ HomOpenBox.subcomplex hij k := by
  classical
  intro q p hp
  apply (mem_iff hij k p).mpr
  by_cases h : t = k
  · subst t
    exact Or.inl hp
  · exact Or.inr ⟨⟨t, h⟩, Or.inr hp⟩

/-- For i ≤ j and t ≠ k, the negative face at t lies in the k-open box. -/
theorem negative_le (hij : i ≤ j) (k t : Interior i j) (ht : t ≠ k) :
    negative i t.val j ≤ HomOpenBox.subcomplex hij k := by
  intro q p hp
  exact (mem_iff hij k p).mpr (Or.inr ⟨⟨t, ht⟩, Or.inl hp⟩)

end CategoryTheory.CoherentRealization.HomBoxDecomposition
