/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEMComonadResolution

import all MathlibExt.CategoryTheory.Monad.BarEMComonadResolution

/-!
# Naturality of the evaluated Eilenberg–Moore bar comparison

An algebra homomorphism induces the same augmented simplicial map through the original
bar at the unique evaluation point and through the free–forgetful comonad resolution.
-/

public noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

/-- For a morphism of `T`-algebras, the comparison from the original evaluated bar to the
free–forgetful comonad resolution intertwines the evaluated `emHom` with the native
`Comonad.resolutionHom`. This is equality of augmented simplicial algebra morphisms. -/
theorem emEvaluatedAugmentedComonadResolutionIso_naturality {A B : T.Algebra} (f : A ⟶ B) :
    (whiskeringObj _ _ emEvalAlgebra).map (emHom f) ≫
        (emEvaluatedAugmentedComonadResolutionIso B).hom =
      (emEvaluatedAugmentedComonadResolutionIso A).hom ≫
        Comonad.resolutionHom T.adj.toComonad f := by
  refine SimplicialObject.Augmented.hom_ext _ _ ?_ ?_
  · change ((whiskeringObj _ _ emEvalAlgebra).map (emHom f)).left ≫
        (emEvaluatedAugmentedComonadResolutionIso B).hom.left =
      (emEvaluatedAugmentedComonadResolutionIso A).hom.left ≫
        (Comonad.resolutionHom T.adj.toComonad f).left
    apply NatTrans.ext
    funext Δ
    induction Δ using Opposite.rec with | op Δ => ?_
    induction Δ using SimplexCategory.rec with | _ n => ?_
    let q := op (SimplexCategory.mk n)
    change ((whiskeringObj _ _ emEvalAlgebra).map (emHom f)).left.app q ≫
        (emEvaluatedAugmentedComonadResolutionIso B).hom.left.app q =
      (emEvaluatedAugmentedComonadResolutionIso A).hom.left.app q ≫
        (Comonad.resolutionHom T.adj.toComonad f).left.app q
    rw [Comonad.resolutionHom_left_app,
      whiskeringObj_map_left_app_mk, emHom_left, twoSidedBarHom_app_op_mk]
    change (barMap (𝟙 emRightModule) (algebraLeftModuleHom f) n).app ⟨PUnit.unit⟩ ≫ _ = _
    rw [barMap_app]
    change (T.free.map ((monadPow T n).map f.f) ≫ 𝟙 _) ≫ (powerIso n B).hom =
      (powerIso n A).hom ≫ (Comonad.comonadPow T.adj.toComonad (n + 1)).map f
    rw [Category.comp_id]
    exact (powerIso_natural n f).symm
  · change ((whiskeringObj _ _ emEvalAlgebra).map (emHom f)).right ≫
        (emEvaluatedAugmentedComonadResolutionIso B).hom.right =
      (emEvaluatedAugmentedComonadResolutionIso A).hom.right ≫
        (Comonad.resolutionHom T.adj.toComonad f).right
    rw [whiskeringObj_map_right, Comonad.resolutionHom_right, emHom_right]
    change f ≫ 𝟙 B = 𝟙 A ≫ f
    rw [Category.comp_id, Category.id_comp]

end CategoryTheory.Monad
