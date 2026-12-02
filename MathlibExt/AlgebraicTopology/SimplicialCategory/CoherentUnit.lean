/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentPresentation

/-!
# Simplex insertion in coherent realization

For a simplicial set `K`, insertion sends each simplex to an enriched functor into `realization K`.
The simplex-operator relation makes these insertions a simplicial map to the coherent nerve.
Endpoint equalities transport the inserted Hom maps to any equal endpoint labels.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization
open SimplicialEnrichment SimplicialQuiver

/-- For a simplex `σ` of `K`, vertices `i,j` and equations identifying their images with `x,y`,
the inserted Hom map at the original endpoints followed by their equality transport equals
`simplexHom K σ i j hx hy`. -/
theorem simplexHom_reindex (K : SSet.{u}) {n : SimplexCategory} (σ : K.obj (op n))
    (i j : coherentSimplex.{u} n) {x y : K _⦋0⦌}
    (hx : vertex K σ i = x) (hy : vertex K σ j = y) :
    simplexHom K σ i j rfl rfl ≫ eqToHom (congrArg₂ (hom K) hx hy) =
      simplexHom K σ i j hx hy := by
  subst x
  subst y
  change simplexHom K σ i j rfl rfl ≫ 𝟙 _ = simplexHom K σ i j rfl rfl
  exact Category.comp_id _

/-- For a simplex operator `f : n ⟶ m` and an `m`-simplex `σ` of `K`, precomposition of its
insertion with `coherentSimplexMap f` equals insertion of `K.map f.op σ`. -/
theorem simplexInto_operator (K : SSet.{u}) {n m : SimplexCategory} (f : n ⟶ m)
    (σ : K.obj (op m)) :
    coherentSimplexMap f ≫ simplexInto K σ = simplexInto K (K.map f.op σ) := by
  refine EnrichedFunctor.ext SSet.{u}
    (F := (coherentSimplexMap f).comp SSet.{u} (simplexInto K σ))
    (G := simplexInto K (K.map f.op σ))
    (fun i => (vertex_operator K f σ i).symm) ?_
  intro i j
  change ((coherentSimplexMap f).map i j ≫
    simplexHom K σ ((coherentSimplexMap f).obj i) ((coherentSimplexMap f).obj j) rfl rfl) ≫
      eqToHom (congrArg₂ (hom K) (vertex_operator K f σ i).symm (vertex_operator K f σ j).symm) =
        simplexHom K (K.map f.op σ) i j rfl rfl
  calc
    _ = (coherentSimplexMap f).map i j ≫
        simplexHom K σ ((coherentSimplexMap f).obj i) ((coherentSimplexMap f).obj j)
          (vertex_operator K f σ i).symm (vertex_operator K f σ j).symm :=
      (Category.assoc _ _ _).trans
        (congrArg (fun g => (coherentSimplexMap f).map i j ≫ g)
          (simplexHom_reindex K σ ((coherentSimplexMap f).obj i)
            ((coherentSimplexMap f).obj j) (vertex_operator K f σ i).symm
              (vertex_operator K f σ j).symm))
    _ = _ := by
      ext q a
      exact _root_.Quotient.sound (Closure.symm (Closure.relation
        (Equations.operator q f σ i j rfl rfl a)))

/-- For a simplicial set `K`, the simplicial map to the coherent nerve of `realization K` that
inserts each simplex as an enriched functor. -/
def unit (K : SSet.{u}) : K ⟶ coherentNerveFunctor.obj (realization K) where
  app n := ↾fun σ => simplexInto K σ
  naturality n m f := by
    ext σ
    exact (simplexInto_operator K f.unop σ).symm

/-- For a simplicial set `K`, degree `n` and simplex `σ`, the degree-`n` component of the unit
sends `σ` to `simplexInto K σ`. -/
theorem unit_app (K : SSet.{u}) (n : SimplexCategory) (σ : K.obj (op n)) :
    (unit K).app (op n) σ = simplexInto K σ := rfl

end CategoryTheory.CoherentRealization
