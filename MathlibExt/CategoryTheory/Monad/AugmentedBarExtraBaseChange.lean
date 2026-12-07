/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.AugmentedBarBaseChangeCoherence

/-!
# Strong base change preserves the chosen extra degeneracy of the monad bar

The augmentation section is the monad unit on the algebra carrier. The extra degeneracy
inserts a unit outside the outermost monad factor, unlike the ordinary degeneracies.
The native augmented bar comparison preserves both of these maps.
-/

noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Monad.StrongEMBaseChange

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {T : Monad C} {S : Monad D} {F : C ⥤ D} (M : StrongEMBaseChange T S F)

private abbrev powerBarIso (T : Monad C) (n : ℕ) (X : C) :
    (monadPow T (n + 1)).obj X ≅ T.obj ((monadPow T n).obj X) :=
  eqToIso (monadPow_succ_obj_eq T n X)

private theorem etaAtPos_last (T : Monad C) (n : ℕ) (X : C) :
    etaAtPos T n (Fin.last n) X ≫ (powerBarIso T n X).hom =
      T.η.app ((monadPow T n).obj X) := by
  induction n generalizing X with
  | zero => exact Category.comp_id _
  | succ n ih => exact ih (T.obj X)

private theorem outerUnitSquare (A : T.Algebra) (n : ℕ) :
    CommSq (etaAtPos T (n + 1) (Fin.last (n + 1)) A.A) (powerBarIso T n A.A).hom
      (powerBarIso T (n + 1) A.A).hom ((resolutionExtra A).s n) := by
  constructor
  rw [etaAtPos_last, resolutionExtra_s, BarRegularContraction.s_app]
  change T.η.app ((monadPow T (n + 1)).obj A.A) =
    eqToHom (monadPow_succ_obj_eq T n A.A) ≫
      T.η.app (T.obj ((monadPow T n).obj A.A)) ≫
      (eqToHom (congrArg T.obj (monadPow_succ_obj_eq T n A.A)).symm)
  have hn : eqToHom (monadPow_succ_obj_eq T n A.A) ≫
      T.η.app (T.obj ((monadPow T n).obj A.A)) =
    T.η.app ((monadPow T (n + 1)).obj A.A) ≫
      T.toFunctor.map (eqToHom (monadPow_succ_obj_eq T n A.A)) := T.η.naturality _
  rw [← Category.assoc, hn, Category.assoc, eqToHom_map,
    BarRegularContraction.eqToHom_comp_symm_eq, Category.comp_id]

private theorem comparedUnit (X : C) :
    F.map (T.η.app X) ≫ (M.comparisonIso.app X).inv = S.η.app (F.obj X) := by
  rw [Iso.comp_inv_eq]
  exact (M.unit_app X).symm

private theorem resolutionExtra_s_square (A : T.Algebra) (n : ℕ) :
    F.map ((resolutionExtra A).s n) ≫ (M.resolutionDegreeIso A (n + 1)).hom =
      (M.resolutionDegreeIso A n).hom ≫ (resolutionExtra (M.lift.obj A)).s n := by
  have left := CommSq.vert_inv (g := F.mapIso (powerBarIso T n A.A))
    (h := F.mapIso (powerBarIso T (n + 1) A.A)) ((outerUnitSquare A n).map F)
  have middle := crossMonadPowerIso_etaAtPos T S F M.comparisonIso.symm M.comparedUnit
    (n + 1) (Fin.last (n + 1)) A.A
  exact ((left.vert_comp (CommSq.mk middle)).vert_comp (outerUnitSquare (M.lift.obj A) n)).w

/-- Mapping the chosen carrier-category contraction along the comparison functor and
transporting by the actual augmented bar isomorphism gives the chosen target contraction. -/
public theorem resolutionExtra_baseChange (A : T.Algebra) :
    SimplicialObject.Augmented.ExtraDegeneracy.ofIso (M.resolutionAugmentedIso A)
      ((resolutionExtra A).map F) = resolutionExtra (M.lift.obj A) := by
  apply SimplicialObject.Augmented.ExtraDegeneracy.ext
  · change (M.resolutionAugmentedIso A).inv.right ≫ F.map (resolutionExtra A).s' ≫
        (M.resolutionAugmentedIso A).hom.left.app (op (SimplexCategory.mk 0)) = _
    rw [resolutionAugmentedIso_inv_right]
    change 𝟙 (F.obj A.A) ≫ (F.map (resolutionExtra A).s' ≫
        (M.resolutionAugmentedIso A).hom.left.app (op (SimplexCategory.mk 0))) = _
    rw [Category.id_comp, resolutionAugmentedIso_hom_left_app_mk]
    exact (congrArg (fun k ↦ F.map (resolutionExtra A).s' ≫ k)
      (M.resolutionDegreeIso_zero_hom A)).trans (by
        rw [resolutionExtra_s', resolutionExtra_s']
        exact M.comparedUnit A.A)
  · funext n
    change (M.resolutionAugmentedIso A).inv.left.app (op (SimplexCategory.mk n)) ≫
        F.map ((resolutionExtra A).s n) ≫
        (M.resolutionAugmentedIso A).hom.left.app (op (SimplexCategory.mk (n + 1))) = _
    have hi := resolutionAugmentedIso_inv_left_app_mk M A n
    have hh := resolutionAugmentedIso_hom_left_app_mk M A (n + 1)
    refine (congrArg (fun k ↦ k ≫ F.map ((resolutionExtra A).s n) ≫
      (M.resolutionAugmentedIso A).hom.left.app (op (SimplexCategory.mk (n + 1)))) hi).trans ?_
    refine (congrArg (fun k ↦ (M.resolutionDegreeIso A n).inv ≫
      F.map ((resolutionExtra A).s n) ≫ k) hh).trans ?_
    exact (congrArg ((M.resolutionDegreeIso A n).inv ≫ ·)
      (M.resolutionExtra_s_square A n)).trans (Iso.inv_hom_id_assoc _ _)

end CategoryTheory.Monad.StrongEMBaseChange
