/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.CotensorRelativeMatching
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-! Test the original pullback-cotensor map, not only membership in a morphism class. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Opposite SimplicialCotensorMatching

namespace CotensorRelativeMatchingTest

universe w u v
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
  (T : SSet.{w}ᵒᵖ ⥤ C ⥤ C) {X Y : C} (p : X ⟶ Y)
  (LX LY : C ⥤ SSet.{w}ᵒᵖ) (hX : LX ⊣ T.flip.obj X) (hY : LY ⊣ T.flip.obj Y)
  (j : SimplexCategory)

/-- The relative matching map is the same original Leibniz pullback of `p` and the boundary. -/
def originalCotensorCornerIso :
    Arrow.mk (ReedyStructure.matchingCorner SimplicialObject.reedyStructure
      (resolutionMap (T.flip.map p)) (op j)) ≅
      Arrow.mk (Functor.PullbackObjObj.ofHasPullback T (SSet.boundary j.len).ι p).π :=
  relativeMatchingArrowIso (T.flip.map p) LX hX LY hY j

example : (originalCotensorCornerIso T p LX LY hX hY j).hom.left = 𝟙 _ := rfl

example :
    (originalCotensorCornerIso T p LX LY hX hY j).hom.right ≫
      (Functor.PullbackObjObj.ofHasPullback T (SSet.boundary j.len).ι p).fst =
    pullback.fst _ _ ≫ (boundaryIso (T.flip.obj X) LX hX j).hom :=
  boundaryCornerTargetIso_fst (T.flip.map p) LX hX LY hY j

example :
    (originalCotensorCornerIso T p LX LY hX hY j).hom.right ≫
      (Functor.PullbackObjObj.ofHasPullback T (SSet.boundary j.len).ι p).snd =
    pullback.snd _ _ :=
  boundaryCornerTargetIso_snd (T.flip.map p) LX hX LY hY j

end CotensorRelativeMatchingTest
