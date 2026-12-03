/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Comonad.BarResolution
public import MathlibExt.CategoryTheory.Monad.Coresolution
public import MathlibExt.CategoryTheory.Monad.BarSimplicial
public import MathlibExt.AlgebraicTopology.SimplicialObject.DataEvaluation
public import MathlibExtTest.CategoryTheory.Comonad.CobarClients

/-!
# Labelled cotriple resolutions, option coresolutions and genuine data evaluation

Distinct natural-number labels detect the counit and comultiplication positions in the
comonad resolution. The option coresolution distinguishes outer and inner unit insertion.
Evaluation, currying and uncurrying act on the actual option bar datum and the nonidentity
Bool negation map.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open MathlibExtTest.CategoryTheory.Comonad.CobarClients (G T)

namespace MathlibExtTest.CategoryTheory.Comonad.ResolutionEvaluationClients

example : (Comonad.resolutionBar G Bool).obj (op (SimplexCategory.mk 0)) =
    (ℕ × Bool) := by rw [Comonad.resolutionBar_obj]; rfl
example : (Comonad.resolutionBar G Bool).obj (op (SimplexCategory.mk 1)) =
    (ℕ × (ℕ × Bool)) := by rw [Comonad.resolutionBar_obj]; rfl

example : (Comonad.resolutionBar G Bool).map (SimplexCategory.δ (0 : Fin 2)).op
    (5, 6, true) = (6, true) := by rw [Comonad.resolutionBar_map_δ_op]; rfl
example : (Comonad.resolutionBar G Bool).map (SimplexCategory.δ (1 : Fin 2)).op
    (5, 6, true) = (5, true) := by rw [Comonad.resolutionBar_map_δ_op]; rfl
example : (Comonad.resolutionBar G Bool).map (SimplexCategory.δ (0 : Fin 3)).op
    (5, 6, 7, true) = (6, 7, true) := by rw [Comonad.resolutionBar_map_δ_op]; rfl
example : (Comonad.resolutionBar G Bool).map (SimplexCategory.δ (1 : Fin 3)).op
    (5, 6, 7, true) = (5, 7, true) := by rw [Comonad.resolutionBar_map_δ_op]; rfl
example : (Comonad.resolutionBar G Bool).map (SimplexCategory.δ (2 : Fin 3)).op
    (5, 6, 7, true) = (5, 6, true) := by rw [Comonad.resolutionBar_map_δ_op]; rfl

example : (Comonad.resolutionBar G Bool).map (SimplexCategory.σ (0 : Fin 1)).op
    (5, true) = (5, 5, true) := by rw [Comonad.resolutionBar_map_σ_op]; rfl
example : (Comonad.resolutionBar G Bool).map (SimplexCategory.σ (0 : Fin 2)).op
    (5, 6, true) = (5, 5, 6, true) := by rw [Comonad.resolutionBar_map_σ_op]; rfl
example : (Comonad.resolutionBar G Bool).map (SimplexCategory.σ (1 : Fin 2)).op
    (5, 6, true) = (5, 6, 6, true) := by rw [Comonad.resolutionBar_map_σ_op]; rfl

example : (Comonad.resolutionBar G Bool).map (SimplexCategory.δ (0 : Fin 2)).op
    (5, 6, true) ≠ (Comonad.resolutionBar G Bool).map
      (SimplexCategory.δ (1 : Fin 2)).op (5, 6, true) := by
  rw [Comonad.resolutionBar_map_δ_op, Comonad.resolutionBar_map_δ_op]
  change ((6, true) : ℕ × Bool) ≠ (5, true)
  decide

example : (Comonad.resolutionBar G Bool).map (SimplexCategory.σ (0 : Fin 2)).op
    (5, 6, true) ≠ (Comonad.resolutionBar G Bool).map
      (SimplexCategory.σ (1 : Fin 2)).op (5, 6, true) := by
  rw [Comonad.resolutionBar_map_σ_op, Comonad.resolutionBar_map_σ_op]
  change ((5, 5, 6, true) : ℕ × (ℕ × (ℕ × Bool))) ≠ (5, 6, 6, true)
  decide

example : (Comonad.resolutionAugmented G Bool).hom.app (op (SimplexCategory.mk 0))
    (5, true) = true := by rw [Comonad.resolutionAugmented_hom_zero]; rfl
example : (Comonad.resolutionHom G (↾not : Bool ⟶ Bool)).left.app
    (op (SimplexCategory.mk 1)) (5, 6, true) = (5, 6, false) := by
  rw [Comonad.resolutionHom_left_app]; rfl

example : (Monad.coresolutionAugmented T Bool).hom.app (SimplexCategory.mk 0)
    true = some true := by rw [Monad.coresolutionAugmented_hom_zero]; rfl
example : (Monad.coresolution T Bool).map (SimplexCategory.δ (0 : Fin 2))
    (none : Option Bool) = some none := by rw [Monad.coresolution_map_δ]; rfl
example : (Monad.coresolution T Bool).map (SimplexCategory.δ (1 : Fin 2))
    (none : Option Bool) = none := by rw [Monad.coresolution_map_δ]; rfl
example : (Monad.coresolution T Bool).map (SimplexCategory.σ (0 : Fin 1))
    (some none : Option (Option Bool)) = none := by rw [Monad.coresolution_map_σ]; rfl
example : (Monad.coresolution T Bool).map (SimplexCategory.σ (0 : Fin 1))
    (some (some true) : Option (Option Bool)) = some true := by
  rw [Monad.coresolution_map_σ]; rfl

example : (Monad.coresolution T Bool).map (SimplexCategory.δ (0 : Fin 2))
    (none : Option Bool) ≠ (Monad.coresolution T Bool).map
      (SimplexCategory.δ (1 : Fin 2)) (none : Option Bool) := by
  rw [Monad.coresolution_map_δ, Monad.coresolution_map_δ]
  change (some none : Option (Option Bool)) ≠ none
  decide

/-- The actual option two-sided bar datum on the regular modules. -/
abbrev datum : SimplicialObject.Data (Type ⥤ Type) :=
  Monad.barData T (Monad.RightModule.regular T) (Monad.LeftModule.regular T)

example : (SimplicialObject.Data.evalObjMap datum (↾not : Bool ⟶ Bool)).app 0
    (some (some true) : Option (Option Bool)) = some (some false) := rfl

example : (((SimplicialObject.Data.curryFunctor).obj datum).map
    (↾not : Bool ⟶ Bool)).app 1
      (some (some (some false)) : Option (Option (Option Bool))) =
        some (some (some true)) := rfl

example : (((SimplicialObject.Data.uncurryFunctor).obj
    ((SimplicialObject.Data.curryFunctor).obj datum)).obj 0).map
      (↾not : Bool ⟶ Bool) (some (some true) : Option (Option Bool)) =
        some (some false) := rfl

end MathlibExtTest.CategoryTheory.Comonad.ResolutionEvaluationClients
