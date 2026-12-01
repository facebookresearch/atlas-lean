/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentSimplex

/-!
# Vertices of the coherent nerve

The zero-dimensional coherent simplex has one object and terminal Hom simplicial sets. Enriched
functors from it to a simplicial category `C` correspond bijectively to objects of `C`, by
evaluation at its unique vertex and constant enriched functors. This correspondence is natural for
enriched functors.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialEnrichment

/-- The unique vertex of the zero-dimensional coherent simplex. -/
def zeroPoint : coherentSimplex.{u} ⦋0⦌ := .mk (.up 0)

/-- Every vertex `i` of the zero-dimensional coherent simplex equals `zeroPoint`. -/
theorem zeroPoint_unique (i : coherentSimplex.{u} ⦋0⦌) : i = zeroPoint := by
  cases i
  congr 1
  apply ULift.ext
  exact Subsingleton.elim (α := Fin 1) _ _

private instance zeroPath_subsingleton (i j : coherentSimplex.{u} ⦋0⦌) :
    Subsingleton (SimplicialThickening.Path i.as j.as) := by
  apply SimplicialThickening.Path.subsingleton_of_forall_not_lt
  intro k hik _
  have h : i.as = k := by
    apply ULift.ext
    exact Subsingleton.elim (α := Fin 1) _ _
  exact (ne_of_lt hik) h

private instance zeroPath_hom_subsingleton (i j : coherentSimplex.{u} ⦋0⦌)
    (a b : SimplicialThickening.Path i.as j.as) : Subsingleton (a ⟶ b) where
  allEq f g := by
    apply InducedCategory.Hom.ext
    exact Subsingleton.elim _ _

/-- For a simplicial category `C`, simplex degree `n` and object `c`, the constant enriched
functor from the coherent simplex of degree `n` to `C` with value `c`. -/
def constantSimplex (C : Carrier.{u}) (n : SimplexCategory) (c : C) : CoherentSimplexIn C n where
  obj _ := c
  map i j := CartesianMonoidalCategory.toUnit (i ⟶[SSet.{u}] j) ≫ eId SSet.{u} c
  map_id i := by ext q a; rfl
  map_comp i j k := by
    ext q a
    exact congr($(e_id_comp SSet.{u} c c).app q ((eId SSet.{u} c).app q PUnit.unit)).symm

/-- For a simplicial category `C` and coherent-nerve zero simplex `σ`, the object obtained by
evaluating `σ` at the unique coherent vertex. -/
def vertexOf (C : Carrier.{u}) (σ : CoherentSimplexIn C ⦋0⦌) : C := σ.obj zeroPoint

/-- For a simplicial category `C` and coherent-nerve zero simplex `σ`, the constant enriched
simplex at `vertexOf C σ` equals `σ`. -/
theorem constant_vertexOf (C : Carrier.{u}) (σ : CoherentSimplexIn C ⦋0⦌) :
    constantSimplex C ⦋0⦌ (vertexOf C σ) = σ := by
  apply (SimplicialNerve.vertexEquiv (ForgetEnrichment SSet.{u} C)).injective
  rfl

/-- For a simplicial category `C`, the bijection between zero simplices of its coherent nerve and
objects of `C`. -/
abbrev verticesEquiv (C : Carrier.{u}) : CoherentSimplexIn C ⦋0⦌ ≃ C :=
  SimplicialNerve.vertexEquiv (ForgetEnrichment SSet.{u} C)

/-- For an enriched functor `F : C ⟶ D` and a coherent-nerve zero simplex `σ`, the object
associated to its image under the coherent nerve equals `F.obj (verticesEquiv C σ)`. -/
theorem verticesEquiv_map (C D : Carrier.{u}) (F : C ⟶ D) (σ : CoherentSimplexIn C ⦋0⦌) :
    verticesEquiv D ((coherentNerveFunctor.map F).app (op ⦋0⦌) σ) =
      F.obj (verticesEquiv C σ) := rfl

end CategoryTheory.SimplicialEnrichment
