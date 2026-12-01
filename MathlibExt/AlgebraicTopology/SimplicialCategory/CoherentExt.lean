/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentUnit
import MathlibExt.AlgebraicTopology.SimplicialCategory.PresentationUniversalProperty

/-!
# Equality of maps from coherent realization

An enriched functor from `realization K` is determined by its object function and its values on the
coherent generating Hom maps. Comparing functors with equal object functions uses the induced
equality transports on the target Hom objects. Endpoint relabeling and replacement of a simplex by
an equal simplex preserve the corresponding generating maps.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization
open SimplicialEnrichment SimplicialQuiver

/-- For enriched functors `F,G : realization K ⟶ C`, equality of their object functions and
equality of all generating Hom maps after transport along that object equality imply `F = G`. -/
theorem hom_ext {K : SSet.{u}} {C : Carrier.{u}} {F G : realization K ⟶ C}
    (hobj : F.obj = G.obj)
    (hgen : ∀ x y, (generator (generatingQuiver K) x y ≫ quotientHom (relations K) x y
      ≫ F.map x y) ≫
      eqToHom (congrArg₂ (fun x y : C => x ⟶[SSet.{u}] y) (congrFun hobj x) (congrFun hobj y)) =
        generator (generatingQuiver K) x y ≫ quotientHom (relations K) x y ≫
          G.map x y) : F = G := by
  apply (presentedInterpretationEquiv (C := C) (relations K)).injective
  apply Subtype.ext
  cases F with
  | mk objF mapF idF compF =>
      cases G with
      | mk objG mapG idG compG =>
          change objF = objG at hobj
          subst objG
          change Interpretation.mk objF
            (fun x y => generator (generatingQuiver K) x y ≫ quotientHom (relations K) x y
              ≫ mapF x y) =
              Interpretation.mk objF
                (fun x y => generator (generatingQuiver K) x y ≫
                  quotientHom (relations K) x y ≫ mapG x y)
          congr 1
          funext x y
          have h := hgen x y
          change (generator (generatingQuiver K) x y ≫ quotientHom (relations K) x y ≫
            mapF x y) ≫ 𝟙 _ =
            generator (generatingQuiver K) x y ≫ quotientHom (relations K) x y ≫ mapG x y at h
          exact (Category.comp_id _).symm.trans h

/-- For a simplex `σ` of `K`, endpoint equations `hx,hy` and further equalities `hxx : x = x′`,
`hyy : y = y′`, postcomposing the inserted Hom map with their equality transport equals
insertion with endpoint equations `hx.trans hxx` and `hy.trans hyy`. -/
theorem simplexHom_reindex_comp (K : SSet.{u}) {n : SimplexCategory} (σ : K.obj (op n))
    (i j : coherentSimplex.{u} n) {x y x' y' : K _⦋0⦌}
    (hx : vertex K σ i = x) (hy : vertex K σ j = y) (hxx : x = x') (hyy : y = y') :
    simplexHom K σ i j hx hy ≫ eqToHom (congrArg₂ (hom K) hxx hyy) =
      simplexHom K σ i j (hx.trans hxx) (hy.trans hyy) := by
  subst x'
  subst y'
  change simplexHom K σ i j hx hy ≫ 𝟙 _ = simplexHom K σ i j hx hy
  exact Category.comp_id _

/-- For equal simplices `σ = τ` of `K`, vertices `i,j`, endpoint equations for both simplices with
common labels `x,y`, and a Hom simplex `a`, the corresponding generating paths are equal. -/
theorem arrowPath_simplex_congr (K : SSet.{u}) {n : SimplexCategory} {σ τ : K.obj (op n)}
    (h : σ = τ) (i j : coherentSimplex.{u} n) {x y : K _⦋0⦌}
    (hx : vertex K σ i = x) (hy : vertex K σ j = y)
    (hx' : vertex K τ i = x) (hy' : vertex K τ j = y) {q : SimplexCategoryᵒᵖ}
    (a : (i ⟶[SSet.{u}] j).obj q) :
    arrowPath K σ i j hx hy a = arrowPath K τ i j hx' hy' a := by
  subst τ
  rfl

end CategoryTheory.CoherentRealization
