/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.AugmentedBarEMBaseChange

/-!
# Naturality of the augmented Eilenberg–Moore bar comparison in the algebra

At a fixed strong base change, the degree comparison is natural in the original algebra.
The degree proof uses the carrier of the existing comparison: naturality of rebracketing
and of the monad-power comparison gives the square, which the faithful forgetful functor
reflects. The augmentation target comparison is the identity of the transported algebra.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Monad

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {T : Monad C} {S : Monad D}

/-- The augmented free bar evaluated at the unique index point, acting on algebra morphisms
by the point evaluation of `emHom`. -/
def emEvaluatedAugmentedFunctor : T.Algebra ⥤ SimplicialObject.Augmented T.Algebra where
  obj := emEvaluatedAugmented
  map f := (SimplicialObject.Augmented.whiskeringObj _ _ emEvalAlgebra).map (emHom f)
  map_id A := by rw [emHom_id, Functor.map_id]; rfl
  map_comp f g := by
    rw [← emHom_comp, Functor.map_comp]
    rfl

/-- In degree `n`, the evaluated bar maps an algebra morphism by applying `T.free` to the
`n`th monad-power map of its carrier arrow. -/
theorem emEvaluatedAugmentedFunctor_map_left_app {A B : T.Algebra} (f : A ⟶ B) (n : ℕ) :
    ((emEvaluatedAugmentedFunctor.map f).left.app (op (SimplexCategory.mk n))) =
      T.free.map ((monadPow T n).map f.f) := by
  change ((emHom f).left.app (op (SimplexCategory.mk n))).app ⟨PUnit.unit⟩ = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk, algebraLeftModuleHom_f_app]
  exact Category.comp_id _

/-- At the augmentation target, the evaluated bar map is the original algebra morphism. -/
theorem emEvaluatedAugmentedFunctor_map_right {A B : T.Algebra} (f : A ⟶ B) :
    (emEvaluatedAugmentedFunctor.map f).right = f := by
  change (emHom f).right.app ⟨PUnit.unit⟩ = f
  rw [emHom_right]
  apply Algebra.Hom.ext
  exact emTargetHom_app_f f _

namespace StrongEMBaseChange

variable {F : C ⥤ D} (M : StrongEMBaseChange T S F)

local notation "evaluated" => emEvaluatedAugmentedFunctor
local notation "transportBar" => SimplicialObject.Augmented.whiskeringObj _ _ M.lift
local notation "Δ[" n "]" => op (SimplexCategory.mk n)

/-- The original augmented comparison is natural for the actual evaluated bar maps as the
source algebra varies, with the transport held fixed. -/
theorem emEvaluatedAugmentedIso_naturality {A B : T.Algebra} (f : A ⟶ B) :
    (transportBar).map ((evaluated).map f) ≫ (M.emEvaluatedAugmentedIso B).hom =
      (M.emEvaluatedAugmentedIso A).hom ≫ (evaluated).map (M.lift.map f) := by
  refine SimplicialObject.Augmented.hom_ext _ _ ?_ ?_
  · apply NatTrans.ext
    funext Δ
    obtain ⟨⟨n⟩⟩ := Δ
    change M.lift.map (((evaluated).map f).left.app Δ[n]) ≫
        (M.emEvaluatedAugmentedIso B).hom.left.app Δ[n] =
      (M.emEvaluatedAugmentedIso A).hom.left.app Δ[n] ≫
        ((evaluated).map (M.lift.map f)).left.app Δ[n]
    rw [emEvaluatedAugmentedFunctor_map_left_app, emEvaluatedAugmentedFunctor_map_left_app,
      M.emEvaluatedAugmentedIso_hom_left_app, M.emEvaluatedAugmentedIso_hom_left_app]
    apply S.forget.map_injective
    change F.map (T.map ((monadPow T n).map f.f)) ≫ S.forget.map (M.emEvaluatedDegreeIso B n).hom =
      S.forget.map (M.emEvaluatedDegreeIso A n).hom ≫ S.map ((monadPow S n).map (F.map f.f))
    rw [M.forget_emEvaluatedDegreeIso_hom, M.forget_emEvaluatedDegreeIso_hom]
    let l (X : C) := eqToIso (monadPow_succ_obj_eq T n X)
    let r (X : D) := eqToIso (monadPow_succ_obj_eq S n X)
    have left : CommSq ((monadPow T (n + 1)).map f.f) (l A.A).hom
        (l B.A).hom (T.map ((monadPow T n).map f.f)) :=
      ⟨monadPow_succ_obj_eq_naturality T n f.f⟩
    have right : CommSq ((monadPow S (n + 1)).map (F.map f.f))
        (r (F.obj A.A)).hom (r (F.obj B.A)).hom
        (S.map ((monadPow S n).map (F.map f.f))) :=
      ⟨monadPow_succ_obj_eq_naturality S n (F.map f.f)⟩
    have first := CommSq.vert_inv (g := F.mapIso (l A.A))
      (h := F.mapIso (l B.A)) (left.map F)
    have middle := crossMonadPowerIso_naturality T S F M.comparisonIso.symm (n + 1) f.f
    exact ((first.vert_comp (CommSq.mk middle)).vert_comp right).w
  · change M.lift.map (((evaluated).map f).right) ≫ (M.emEvaluatedAugmentedIso B).hom.right =
      (M.emEvaluatedAugmentedIso A).hom.right ≫ ((evaluated).map (M.lift.map f)).right
    rw [emEvaluatedAugmentedFunctor_map_right, emEvaluatedAugmentedFunctor_map_right,
      M.emEvaluatedAugmentedIso_hom_right, M.emEvaluatedAugmentedIso_hom_right]
    exact (Category.comp_id (M.lift.map f)).trans (Category.id_comp (M.lift.map f)).symm

/-- Transporting the evaluated augmented bar and taking the evaluated augmented bar of the
transported algebra are naturally isomorphic, with the original comparison in each component. -/
def emEvaluatedAugmentedNatIso :
    emEvaluatedAugmentedFunctor ⋙ transportBar ≅ M.lift ⋙ emEvaluatedAugmentedFunctor :=
  NatIso.ofComponents M.emEvaluatedAugmentedIso (by
    intro A B f
    exact M.emEvaluatedAugmentedIso_naturality f)

/-- Evaluation of the natural isomorphism recovers the original augmented comparison. -/
@[simp] theorem emEvaluatedAugmentedNatIso_app (A : T.Algebra) :
    M.emEvaluatedAugmentedNatIso.app A = M.emEvaluatedAugmentedIso A := rfl

end StrongEMBaseChange

end CategoryTheory.Monad
