/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FreeEvaluation

/-!
# Universal property of the free simplicial category

For a simplicial quiver `Q` and a simplicially enriched category `C`, enriched functors from the
free category on `Q` to `C` correspond bijectively to interpretations of its generating Hom objects
in `C`. Restriction to generators and extension by path evaluation are inverse. This follows from
the universal property of the associated simplicial computad.
-/

noncomputable section
universe u v
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialQuiver
variable {O : Type u} (Q : Data O) {C : Type v} [EnrichedCategory SSet.{u} C]

/-- For a simplicial quiver `Q` and simplicially enriched category `C`, enriched functors from
`free Q` to `C` correspond bijectively to enriched functors from the associated computad to
`C` by change of vertex labels. -/
def computadFunctorEquiv :
    (EnrichedFunctor SSet.{u} (free Q) C) ≃
      EnrichedFunctor SSet.{u} (computad Q).Object C where
  toFun F := EnrichedFunctor.comp SSet.{u} (fromComputad Q) F
  invFun F := EnrichedFunctor.comp SSet.{u} (toComputad Q) F
  left_inv F := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ => rfl) ?_
    intro x y
    ext n p
    change (F.map x y).app n (fromNativePath Q n (toNativePath Q n p)) = (F.map x y).app n p
    exact congrArg ((F.map x y).app n) (fromNativePath_toNativePath Q n p)
  right_inv F := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ => rfl) ?_
    intro x y
    ext n p
    change (F.map x y).app n (toNativePath Q n (fromNativePath Q n p)) = (F.map x y).app n p
    exact congrArg ((F.map x y).app n) (toNativePath_fromNativePath Q n p)

/-- For a simplicial quiver `Q` and simplicially enriched category `C`, enriched functors from
`free Q` to `C` correspond bijectively to interpretations of `Q` in `C`. -/
def interpretationEquiv :
    (EnrichedFunctor SSet.{u} (free Q) C) ≃ Interpretation Q C :=
  (computadFunctorEquiv Q).trans
    ((SSet.SimplicialComputad.functorEquiv (computad Q)).trans assignmentEquiv)

/-- For an enriched functor `F : free Q ⟶ C`, its interpretation of the simplicial quiver `Q`
obtained by restriction to generating arrows. -/
def restrict (F : EnrichedFunctor SSet.{u} (free Q) C) : Interpretation Q C :=
  interpretationEquiv Q F

/-- For an enriched functor `F : free Q ⟶ C` and a degree-`n` path `p` from `x` to `y`, evaluation
of `p` under the restricted interpretation equals `(F.map x y).app n p`. -/
theorem evalPath_restrict (F : EnrichedFunctor SSet.{u} (free Q) C)
    (n : SimplexCategoryᵒᵖ) {x y : O} (p : Path Q n x y) :
    (restrict Q F).evalPath n p = (F.map x y).app n p := by
  have h := SSet.SimplicialComputad.functor_map_path (computad Q)
    (EnrichedFunctor.comp SSet.{u} (fromComputad Q) F) n (toNativePath Q n p)
  change (F.map x y).app n (fromNativePath Q n (toNativePath Q n p)) =
    (restrict Q F).evalPath n p at h
  exact h.symm.trans (congrArg ((F.map x y).app n) (fromNativePath_toNativePath Q n p))

/-- For an enriched functor `F : free Q ⟶ C`, extending its restriction to the generators gives
`F`. -/
theorem extend_restrict (F : EnrichedFunctor SSet.{u} (free Q) C) :
    (restrict Q F).extend = F := (interpretationEquiv Q).left_inv F

/-- For an interpretation `I` of `Q` in `C`, restricting its free enriched extension gives `I`. -/
theorem restrict_extend (I : Interpretation Q C) : restrict Q I.extend = I :=
  (interpretationEquiv Q).right_inv I

end CategoryTheory.SimplicialQuiver
