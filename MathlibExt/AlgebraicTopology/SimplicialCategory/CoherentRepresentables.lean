/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Coherent realization of standard simplices

For every simplex degree `n`, realization of the standard simplex `Δ[n]` is isomorphic as a
simplicial category to the coherent simplex of degree `n`. Both categories corepresent degree-`n`
simplices of the coherent nerve. The comparison sends standard-simplex vertices to the corresponding
coherent vertices and commutes with all simplex operators.

## References

- Emily Riehl, *Homotopy coherent structures*, arXiv:1801.07404v1, Definition II.2.1,
https://arxiv.org/abs/1801.07404v1.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization
open SimplicialEnrichment

/-- For a simplex degree `n`, the functor assigning to a small simplicial category the degree-`n`
simplices of its coherent nerve. -/
def simplexEvaluation (n : SimplexCategory) : Carrier.{u} ⥤ Type u :=
  coherentNerveFunctor ⋙ SSet.evaluation.obj (op n)

/-- For every simplex degree `n`, the coherent simplex corepresents degree-`n` simplices of the
coherent nerve. -/
def corepresentedBySimplex (n : SimplexCategory) :
    (simplexEvaluation.{u} n).CorepresentableBy (coherentSimplex n) where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := rfl

/-- For every simplex degree `n`, realization of the standard simplex corepresents degree-`n`
simplices of the coherent nerve, using the realization-nerve adjunction and Yoneda. -/
def corepresentedByRealization (n : SimplexCategory) :
    (simplexEvaluation.{u} n).CorepresentableBy (realization (SSet.stdSimplex.obj n)) where
  homEquiv := (realizationAdjunction.homEquiv (SSet.stdSimplex.obj n) _).trans SSet.yonedaEquiv
  homEquiv_comp g f := by
    change SSet.yonedaEquiv (realizationAdjunction.homEquiv _ _ (f ≫ g)) =
      (coherentNerveFunctor.map g).app (op n) (SSet.yonedaEquiv
        (realizationAdjunction.homEquiv _ _ f))
    exact (congrArg SSet.yonedaEquiv (realizationAdjunction.homEquiv_naturality_right f g)).trans
      (SSet.yonedaEquiv_comp _ _)

/-- For every simplex degree `n`, the isomorphism from realization of the standard simplex `Δ[n]`
to the coherent simplex of degree `n`. -/
def simplexIso (n : SimplexCategory) : realization (SSet.stdSimplex.{u}.obj n) ≅
  coherentSimplex.{u} n :=
  (corepresentedByRealization n).uniqueUpToIso (corepresentedBySimplex n)

/-- For degree `n`, the forward standard-simplex comparison is the realization adjunction
transpose of the simplex corresponding under Yoneda to the identity coherent functor. -/
theorem simplexIso_hom_eq (n : SimplexCategory) :
    (simplexIso.{u} n).hom = (realizationAdjunction.homEquiv (SSet.stdSimplex.obj n)
      (coherentSimplex n)).symm
      (SSet.yonedaEquiv.symm (𝟙 (coherentSimplex n))) := rfl

/-- For degree `n`, the inverse standard-simplex comparison equals insertion of the simplex
corresponding under Yoneda to the identity map of `Δ[n]`. -/
theorem simplexIso_inv_eq (n : SimplexCategory) :
    (simplexIso.{u} n).inv =
      simplexInto (SSet.stdSimplex.{u}.obj n) (SSet.yonedaEquiv (𝟙
        (SSet.stdSimplex.{u}.obj n))) := by
  change SSet.yonedaEquiv
    (realizationAdjunction.homEquiv (SSet.stdSimplex.{u}.obj n) _ (𝟙 _)) = _
  rw [realizationAdjunction.homEquiv_id]
  rfl

/-- For degree `n` and vertex `i : Fin (n.len + 1)`, the forward comparison sends the
standard-simplex vertex represented by the constant map at `i` to the coherent vertex
`SimplicialThickening.mk (ULift.up i)`. -/
theorem simplexIso_hom_obj (n : SimplexCategory) (i : Fin (n.len + 1)) :
    (simplexIso.{u} n).hom.obj (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n i)) =
      SimplicialThickening.mk (ULift.up i) := rfl

/-- For degree `n`, the realization adjunction sends the forward standard-simplex comparison to
the coherent-nerve simplex corresponding under Yoneda to the identity coherent functor. -/
theorem simplexIso_hom_adjunction (n : SimplexCategory) :
    realizationAdjunction.homEquiv (SSet.stdSimplex.{u}.obj n) (coherentSimplex n)
      (simplexIso n).hom =
      SSet.yonedaEquiv.symm (𝟙 (coherentSimplex n)) := by
  rw [simplexIso_hom_eq]
  exact (realizationAdjunction.homEquiv _ _).apply_symm_apply _

/-- For any simplex operator `f : n ⟶ m`, realization of `SSet.stdSimplex.map f` followed by the
comparison at `m` equals the comparison at `n` followed by `coherentSimplexMap f`. -/
theorem simplexIso_naturality {n m : SimplexCategory} (f : n ⟶ m) :
    realizationMap (SSet.stdSimplex.{u}.map f) ≫ (simplexIso m).hom =
      (simplexIso n).hom ≫ coherentSimplexMap f := by
  apply (realizationAdjunction.homEquiv (SSet.stdSimplex.obj n) (coherentSimplex m)).injective
  have hl := realizationAdjunction.homEquiv_naturality_left (SSet.stdSimplex.map f)
    (simplexIso m).hom
  have hr := realizationAdjunction.homEquiv_naturality_right (simplexIso n).hom
    (coherentSimplexMap f)
  have hleft := SSet.yonedaEquiv_symm_naturality_left
    (X := coherentNerveFunctor.obj (coherentSimplex.{u} m)) f (𝟙 (coherentSimplex m))
  have hright := SSet.yonedaEquiv_symm_comp
    (X := coherentNerveFunctor.obj (coherentSimplex.{u} n)) (n := n) (𝟙 (coherentSimplex n))
    (coherentNerveFunctor.map (coherentSimplexMap f))
  change SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm (𝟙 (coherentSimplex.{u} m)) =
    (SSet.yonedaEquiv.symm (coherentSimplexMap f ≫ 𝟙 (coherentSimplex m)) :
      SSet.stdSimplex.obj n ⟶ coherentNerveFunctor.obj (coherentSimplex m)) at hleft
  change SSet.yonedaEquiv.symm (𝟙 (coherentSimplex.{u} n)) ≫
    coherentNerveFunctor.map (coherentSimplexMap f) =
      (SSet.yonedaEquiv.symm (𝟙 (coherentSimplex n) ≫ coherentSimplexMap f) :
        SSet.stdSimplex.obj n ⟶ coherentNerveFunctor.obj (coherentSimplex m)) at hright
  let E : (SSet.stdSimplex.{u}.obj n ⟶ coherentNerveFunctor.obj (coherentSimplex m)) ≃
      (coherentSimplex n ⟶ coherentSimplex m) := SSet.yonedaEquiv
  have hm := hleft.trans (congrArg E.symm (Category.comp_id (coherentSimplexMap f)))
  have hn := hright.trans (congrArg E.symm (Category.id_comp (coherentSimplexMap f)))
  exact (hl.trans (congrArg (fun t => SSet.stdSimplex.map f ≫
    t) (simplexIso_hom_adjunction m))).trans
    ((hm.trans hn.symm).trans
      (hr.trans (congrArg (fun t => t ≫ coherentNerveFunctor.map (coherentSimplexMap f))
        (simplexIso_hom_adjunction n))).symm)

end CategoryTheory.CoherentRealization
