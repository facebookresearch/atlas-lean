/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore

/-!
# Invertible algebra actions under strong base change

The chosen transported action is invertible exactly when the image of the source action is.
This also gives a criterion for the original degree-zero bar augmentation after base change.
-/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Monad.StrongEMBaseChange

universe v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {T : Monad C} {S : Monad D} {F : C ⥤ D} (M : StrongEMBaseChange T S F)

/-- The actual transported action is invertible exactly when the image of the original
action is; the strong comparison is the invertible first factor of the action. -/
theorem isIso_lift_action_iff_map (A : T.Algebra) :
    IsIso (M.lift.obj A).a ↔ IsIso (F.map A.a) := by
  change IsIso (M.comparison.app A.A ≫ F.map A.a) ↔ IsIso (F.map A.a)
  exact isIso_comp_left_iff (M.comparison.app A.A) (F.map A.a)

/-- Strong base change preserves invertibility of the original algebra action. -/
theorem isIso_lift_action (A : T.Algebra) [IsIso A.a] : IsIso (M.lift.obj A).a :=
  (M.isIso_lift_action_iff_map A).2 inferInstance

/-- A carrier functor reflecting isomorphisms makes strong base change reflect
invertibility of the algebra action as well. -/
theorem isIso_lift_action_iff [F.ReflectsIsomorphisms] (A : T.Algebra) :
    IsIso (M.lift.obj A).a ↔ IsIso A.a := by
  constructor
  · intro h
    let : IsIso (F.map A.a) := (M.isIso_lift_action_iff_map A).1 h
    exact isIso_of_reflects_iso A.a F
  · intro h
    let : IsIso A.a := h
    exact M.isIso_lift_action A

private theorem isIso_bar_zero_iff_action {E : Type*} [Category E] {U : Monad E}
    (A : U.Algebra) : IsIso ((emEvaluatedAugmented A).hom.app (op (SimplexCategory.mk 0))) ↔
      IsIso A.a := by
  let a₀ := (emEvaluatedAugmented A).hom.app (op (SimplexCategory.mk 0))
  have h : U.forget.map a₀ = A.a :=
    (SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk
      U.forget (emEvaluatedAugmented A) 0).symm.trans (emLiteralAugmented_hom_zero A)
  constructor
  · intro ha
    let : IsIso a₀ := ha
    exact h ▸ (U.forget.mapIso (asIso a₀)).isIso_hom
  · intro ha
    let : IsIso (U.forget.map a₀) := h.symm ▸ ha
    exact isIso_of_reflects_iso a₀ U.forget

/-- With isomorphism-reflecting transport, the original degree-zero augmentation of the
transported algebra bar is invertible exactly when that of the source algebra bar is. -/
theorem isIso_lift_bar_zero_iff [F.ReflectsIsomorphisms] (A : T.Algebra) :
    IsIso ((emEvaluatedAugmented (M.lift.obj A)).hom.app (op (SimplexCategory.mk 0))) ↔
      IsIso ((emEvaluatedAugmented A).hom.app (op (SimplexCategory.mk 0))) :=
  (isIso_bar_zero_iff_action (M.lift.obj A)).trans
    ((M.isIso_lift_action_iff A).trans (isIso_bar_zero_iff_action A).symm)

end CategoryTheory.Monad.StrongEMBaseChange
