/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.BarResolutionTransport
public import Mathlib.CategoryTheory.Whiskering
import all MathlibExt.CategoryTheory.Comonad.BarResolutionTransport

/-! # Compatible transformations of augmented comonad resolution transports -/

public noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented

namespace CategoryTheory.Comonad

variable {C D : Type*} [Category* C] [Category* D]
  (G : Comonad C) (H : Comonad D) {F K : C ⥤ D}
  (α : G.toFunctor ⋙ F ≅ F ⋙ H.toFunctor) (β : G.toFunctor ⋙ K ≅ K ⋙ H.toFunctor)
  (τ : F ⟶ K)
  (compatible : ∀ X, τ.app (G.obj X) ≫ β.hom.app X = α.hom.app X ≫ H.map (τ.app X))

include compatible in
private lemma power_twoCell (n : ℕ) (X : C) :
    τ.app ((comonadPow G n).obj X) ≫ (powerIso G H K β n X).hom =
      (powerIso G H F α n X).hom ≫ (comonadPow H n).map (τ.app X) := by
  induction n generalizing X with
  | zero =>
    change τ.app X ≫ 𝟙 _ = 𝟙 _ ≫ τ.app X
    rw [Category.comp_id, Category.id_comp]
  | succ n ih =>
    rw [power_succ G H K β n X, power_succ G H F α n X]
    change τ.app ((comonadPow G n).obj (G.obj X)) ≫
        ((powerIso G H K β n (G.obj X)).hom ≫ (comonadPow H n).map (β.hom.app X)) =
      ((powerIso G H F α n (G.obj X)).hom ≫ (comonadPow H n).map (α.hom.app X)) ≫
        (comonadPow H n).map (H.map (τ.app X))
    rw [← Category.assoc, ih, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f ↦ (powerIso G H F α n (G.obj X)).hom ≫
      (comonadPow H n).map f) (compatible X)

variable (cα : ∀ X, α.hom.app X ≫ H.ε.app (F.obj X) = F.map (G.ε.app X))
  (dα : ∀ X, F.map (G.δ.app X) ≫ α.hom.app (G.obj X) ≫ H.map (α.hom.app X) =
    α.hom.app X ≫ H.δ.app (F.obj X))
  (cβ : ∀ X, β.hom.app X ≫ H.ε.app (K.obj X) = K.map (G.ε.app X))
  (dβ : ∀ X, K.map (G.δ.app X) ≫ β.hom.app (G.obj X) ≫ H.map (β.hom.app X) =
    β.hom.app X ≫ H.δ.app (K.obj X))

include compatible in
/-- The native augmented resolution comparisons commute with a carrier natural transformation
compatible with the two intertwiners. No invertibility of the transformation is needed. -/
theorem resolutionAugmentedTransportIso_twoCell :
    Functor.whiskerLeft (resolutionAugmentedFunctor G) ((whiskering C D).map τ) ≫
      (resolutionAugmentedTransportIso G H K β cβ dβ).hom =
    (resolutionAugmentedTransportIso G H F α cα dα).hom ≫
      Functor.whiskerRight τ (resolutionAugmentedFunctor H) := by
  apply NatTrans.ext
  funext X
  apply SimplicialObject.Augmented.hom_ext
  · apply NatTrans.ext
    funext s
    obtain ⟨⟨n⟩⟩ := s
    change τ.app ((comonadPow G (n + 1)).obj X) ≫ (powerIso G H K β (n + 1) X).hom =
      (powerIso G H F α (n + 1) X).hom ≫
        (resolutionHom H (τ.app X)).left.app (op (SimplexCategory.mk n))
    rw [resolutionHom_left_app]
    exact power_twoCell G H α β τ compatible (n + 1) X
  · change τ.app X ≫ 𝟙 _ = 𝟙 _ ≫ (resolutionHom H (τ.app X)).right
    rw [resolutionHom_right]
    exact (Category.comp_id (τ.app X)).trans (Category.id_comp (τ.app X)).symm

end CategoryTheory.Comonad
