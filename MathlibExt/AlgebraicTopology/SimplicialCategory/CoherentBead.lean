/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentUnit

/-!
# Beads in coherent realization

For a simplicial set `K`, a bead from `x` to `y` consists of an outer simplex whose first and last
vertices have images `x,y`, together with a simplex of the coherent Hom between these endpoints. It
determines a coherent generator and hence a Hom simplex of `realization K`. Its evaluation commutes
with Hom simplex operators and with outer simplex operators.
-/

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.CoherentBead

open SimplicialEnrichment SimplicialQuiver

/-- For a natural number `n`, the first vertex, labeled `0`, of the coherent `n`-simplex. -/
def initial (n : ℕ) : coherentSimplex.{u} ⦋n⦌ :=
  SimplicialThickening.mk (ULift.up (0 : Fin (n + 1)))

/-- For a natural number `n`, the last vertex, labeled `Fin.last n`, of the coherent `n`-simplex. -/
def terminal (n : ℕ) : coherentSimplex.{u} ⦋n⦌ :=
  SimplicialThickening.mk (ULift.up (Fin.last n))

/-- For vertices `x,y` of `K` and degree `q`, a simplex of `K` with first and last vertex images
`x,y` and a degree-`q` coherent Hom simplex between these endpoints. -/
structure Bead (K : SSet.{u}) (x y : K _⦋0⦌) (q : SimplexCategoryᵒᵖ) where
  /-- The dimension of the outer simplex of the bead. -/
  dimension : ℕ
  /-- The outer simplex of `K` in the bead dimension. -/
  simplex : K _⦋dimension⦌
  /-- The equation identifying the image of the first vertex with `x`. -/
  source_eq : vertex K simplex (initial dimension) = x
  /-- The equation identifying the image of the last vertex with `y`. -/
  target_eq : vertex K simplex (terminal dimension) = y
  /-- The degree-`q` simplex of the coherent Hom from the first to the last vertex. -/
  coefficient : ((initial dimension) ⟶[SSet.{u}] (terminal dimension)).obj q

namespace Bead

variable {K : SSet.{u}} {x y : K _⦋0⦌} {q r : SimplexCategoryᵒᵖ}

/-- For a bead `b : Bead K x y q`, its coherent generator in degree `q` from `x` to `y`. -/
def toArrow (b : Bead K x y q) : Arrow K x y q :=
  ⟨⦋b.dimension⦌, b.simplex, initial b.dimension, terminal b.dimension,
    b.source_eq, b.target_eq, b.coefficient⟩

/-- For a bead `b : Bead K x y q`, the degree-`q` Hom simplex of `realization K` represented by
its generating path. -/
def evaluation (b : Bead K x y q) : (hom K x y).obj q :=
  (simplexHom K b.simplex (initial b.dimension) (terminal b.dimension)
    b.source_eq b.target_eq).app q b.coefficient

/-- For a simplex operator `f : q ⟶ r` and bead `b`, apply `f` to its coherent Hom coefficient to
obtain a degree-`r` bead with the same outer simplex and endpoints. -/
def map (f : q ⟶ r) (b : Bead K x y q) : Bead K x y r :=
  ⟨b.dimension, b.simplex, b.source_eq, b.target_eq,
    ((initial b.dimension) ⟶[SSet.{u}] (terminal b.dimension)).map f b.coefficient⟩

/-- For a simplex operator `f : q ⟶ r` and bead `b`, converting `b.map f` to a coherent generator
equals applying `f` to the generator of `b`. -/
theorem toArrow_map (f : q ⟶ r) (b : Bead K x y q) :
    (b.map f).toArrow = b.toArrow.map f := rfl

/-- For a simplex operator `f : q ⟶ r` and bead `b`, applying the realization Hom operator to its
evaluation equals evaluating `b.map f`. -/
theorem evaluation_map (f : q ⟶ r) (b : Bead K x y q) :
    (hom K x y).map f b.evaluation = (b.map f).evaluation :=
  ConcreteCategory.congr_hom
    ((simplexHom K b.simplex (initial b.dimension) (terminal b.dimension)
      b.source_eq b.target_eq).naturality f).symm b.coefficient

end Bead

/-- For a simplex operator `f : n ⟶ m`, an `m`-simplex `σ` of `K`, vertices `i,j` of `n` and
endpoint equations for `K.map f.op σ`, its inserted Hom factors through the Hom map of
`coherentSimplexMap f` followed by insertion for `σ` at the image vertices. -/
theorem simplexHom_operator {K : SSet.{u}} {n m : SimplexCategory}
    (f : n ⟶ m) (σ : K.obj (op m)) (i j : coherentSimplex.{u} n)
    {x y : K _⦋0⦌} (hx : vertex K (K.map f.op σ) i = x)
    (hy : vertex K (K.map f.op σ) j = y) :
    simplexHom K (K.map f.op σ) i j hx hy =
      (coherentSimplexMap f).map i j ≫
        simplexHom K σ ((coherentSimplexMap f).obj i) ((coherentSimplexMap f).obj j)
          ((vertex_operator K f σ i).symm.trans hx)
          ((vertex_operator K f σ j).symm.trans hy) := by
  ext q a
  exact _root_.Quotient.sound
    (Closure.relation (Equations.operator q f σ i j hx hy a))

/-- For equal coherent vertices `i = i′`, `j = j′` of a simplex `σ` and endpoint equations
identifying both pairs with common labels `x,y`, source Hom transport followed by insertion at
`i′,j′` equals insertion at `i,j`. -/
theorem simplexHom_source_transport {K : SSet.{u}} {n : SimplexCategory}
    (σ : K.obj (op n)) {i j i' j' : coherentSimplex.{u} n}
    (hi : i = i') (hj : j = j') {x y : K _⦋0⦌}
    (hx : vertex K σ i = x) (hy : vertex K σ j = y)
    (hx' : vertex K σ i' = x) (hy' : vertex K σ j' = y) :
    eqToHom (congrArg₂ (fun a b : coherentSimplex.{u} n => a ⟶[SSet.{u}] b) hi hj) ≫
      simplexHom K σ i' j' hx' hy' = simplexHom K σ i j hx hy := by
  cases hi
  cases hj
  exact Category.id_comp _

end CategoryTheory.CoherentRealization.CoherentBead
