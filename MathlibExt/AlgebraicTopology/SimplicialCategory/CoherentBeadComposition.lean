/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentBead

/-!
# Endpoints, identity beads and composition

For a bead in a simplicial set, restriction of its outer simplex to the first and last vertices
gives its specified endpoints. A zero-dimensional identity bead evaluates to the empty path.
Insertion of Hom maps preserves coherent composition and factors through an outer simplex operator
when the outer simplices and endpoint images are identified.
-/

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.CoherentBead

open SimplicialEnrichment SimplicialQuiver

/-- For a bead `b : Bead K x y q`, the map represented by its outer simplex restricted along the
first-vertex inclusion is the map represented by the vertex `x`. -/
theorem Bead.first_map {K : SSet.{u}} {x y : K _⦋0⦌}
    {q : SimplexCategoryᵒᵖ} (b : Bead K x y q) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋b.dimension⦌ 0) ≫
      SSet.yonedaEquiv.symm b.simplex = SSet.yonedaEquiv.symm x := by
  rw [SSet.yonedaEquiv_symm_naturality_left]
  exact congrArg SSet.yonedaEquiv.symm b.source_eq

/-- For a bead `b : Bead K x y q`, the map represented by its outer simplex restricted along the
last-vertex inclusion is the map represented by the vertex `y`. -/
theorem Bead.last_map {K : SSet.{u}} {x y : K _⦋0⦌}
    {q : SimplexCategoryᵒᵖ} (b : Bead K x y q) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋b.dimension⦌ (Fin.last b.dimension)) ≫
      SSet.yonedaEquiv.symm b.simplex = SSet.yonedaEquiv.symm y := by
  rw [SSet.yonedaEquiv_symm_naturality_left]
  exact congrArg SSet.yonedaEquiv.symm b.target_eq

private theorem bead_vertex_zero (K : SSet.{u}) (x : K _⦋0⦌) :
    vertex K x (initial 0) = x := by
  have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [hc]
  exact ConcreteCategory.congr_hom (K.map_id (op ⦋0⦌)) x

/-- For a simplicial set `K`, vertex `x` and degree `q`, the zero-dimensional bead from `x` to
itself with the enriched identity coefficient. -/
def identity (K : SSet.{u}) (x : K _⦋0⦌) (q : SimplexCategoryᵒᵖ) :
    Bead K x x q :=
  ⟨0, x, bead_vertex_zero K x, bead_vertex_zero K x,
    (eId SSet.{u} (initial 0)).app q PUnit.unit⟩

/-- For a simplicial set `K`, vertex `x` and degree `q`, the identity bead evaluates to the
quotient class of the empty path at `x`. -/
theorem evaluation_identity (K : SSet.{u}) (x : K _⦋0⦌) (q : SimplexCategoryᵒᵖ) :
    (identity K x q).evaluation =
      _root_.Quotient.mk (congruence (relations K) q x x)
        (@Quiver.Path.nil (K _⦋0⦌) (quiverAt (generatingQuiver K) q) x) :=
  _root_.Quotient.sound
    (Closure.relation (Equations.identity q x (initial 0) (bead_vertex_zero K x)))

/-- For a simplex `σ` of `K`, coherent vertices `i,j,k` and equations identifying their images
with `x,y,z`, coherent composition followed by insertion into the Hom at `x,z` equals
insertion of both Hom factors followed by composition in `realization K`. -/
theorem simplexHom_composition {K : SSet.{u}} {n : SimplexCategory}
    (σ : K.obj (op n)) (i j k : coherentSimplex.{u} n)
    {x y z : K _⦋0⦌} (hx : vertex K σ i = x) (hy : vertex K σ j = y)
    (hz : vertex K σ k = z) :
    eComp SSet.{u} i j k ≫ simplexHom K σ i k hx hz =
      (simplexHom K σ i j hx hy ⊗ₘ simplexHom K σ j k hy hz) ≫
        eComp SSet.{u} (C := realization K) x y z := by
  ext q a
  obtain ⟨a, b⟩ := a
  exact _root_.Quotient.sound
    (Closure.relation (Equations.composition q σ i j k hx hy hz a b))

/-- For a simplex operator `f : n ⟶ m`, simplices `σ,α` with `K.map f.op σ = α`, equalities
identifying the images of `i,j` with `i′,j′`, and endpoint equations with common labels `x,y`,
the Hom map of `f` followed by vertex transport and insertion for `σ` equals insertion for
`α`. -/
theorem source_operator_factor {K : SSet.{u}} {n m : SimplexCategory}
    (f : n ⟶ m) (σ : K.obj (op m)) (α : K.obj (op n))
    (hα : K.map f.op σ = α) (i j : coherentSimplex.{u} n)
    (i' j' : coherentSimplex.{u} m)
    (hi : (coherentSimplexMap f).obj i = i')
    (hj : (coherentSimplexMap f).obj j = j')
    {x y : K _⦋0⦌} (hx : vertex K α i = x) (hy : vertex K α j = y)
    (hx' : vertex K σ i' = x) (hy' : vertex K σ j' = y) :
    (coherentSimplexMap f).map i j ≫
      eqToHom (congrArg₂ (fun a b : coherentSimplex.{u} m => a ⟶[SSet.{u}] b) hi hj) ≫
        simplexHom K σ i' j' hx' hy' =
      simplexHom K α i j hx hy := by
  subst α
  have hs := simplexHom_source_transport σ hi hj
    ((vertex_operator K f σ i).symm.trans hx)
    ((vertex_operator K f σ j).symm.trans hy) hx' hy'
  exact (congrArg (fun g => (coherentSimplexMap f).map i j ≫ g) hs).trans
    (simplexHom_operator f σ i j hx hy).symm

end CategoryTheory.CoherentRealization.CoherentBead
