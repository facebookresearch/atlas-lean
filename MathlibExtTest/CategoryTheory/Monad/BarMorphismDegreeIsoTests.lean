/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarMorphismDegreeIso
import Mathlib.CategoryTheory.Monad.Types

/-! Positive bar degrees retain both collisions and inverses of pointed option maps. -/

noncomputable section

open CategoryTheory CategoryTheory.Monad

namespace BarMorphismDegreeIsoTests

private abbrev T : Monad Type := ofTypeMonad Option

private def pointed (X : Type) (x : X) : T.Algebra where
  A := X
  a := ↾fun o ↦ o.getD x
  unit := by ext y; rfl
  assoc := by ext o; rcases o with _ | _ | y <;> rfl

private def collapse : pointed (Bool × Bool) (false, false) ⟶ pointed Bool false where
  f := ↾fun x ↦ x.1 && x.2
  h := by ext o; cases o <;> rfl

private def flipUp : pointed Bool false ⟶ pointed (ULift.{0} Bool) ⟨true⟩ where
  f := ↾fun b ↦ ⟨!b⟩
  h := by ext o; cases o <;> rfl

private def flipDown : pointed (ULift.{0} Bool) ⟨true⟩ ⟶ pointed Bool false where
  f := ↾fun b ↦ !b.down
  h := by ext o; cases o <;> rfl

private def liftedIso : pointed Bool false ≅ pointed (ULift.{0} Bool) ⟨true⟩ where
  hom := flipUp
  inv := flipDown
  hom_inv_id := by apply Monad.Algebra.Hom.ext; ext b; cases b <;> rfl
  inv_hom_id := by apply Monad.Algebra.Hom.ext; ext b; rcases b with ⟨b⟩; cases b <;> rfl

private abbrev degree {A B : T.Algebra} (f : A ⟶ B) (n : ℕ) :=
  emEvalAlgebra.map ((emHom f).left.app (Opposite.op (SimplexCategory.mk n)))

private theorem readDegree {A B : T.Algebra} (f : A ⟶ B) (n : ℕ) :
    (degree f n).f = T.map ((monadPow T n).map f.f) := by
  change (((emHom f).left.app (Opposite.op (SimplexCategory.mk n))).app
    (Discrete.mk PUnit.unit)).f = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk]
  change ((emRightModule (T := T)).functor.map ((monadPow T n).map f.f) ≫ 𝟙 _).f = _
  rw [Category.comp_id]
  exact emRightModule_functor_map_f ((monadPow T n).map f.f)

private abbrev collision₁ : Option (Option (Bool × Bool)) := some (some (false, true))
private abbrev collision₂ : Option (Option (Bool × Bool)) := some (some (true, false))

example : (degree collapse 1).f collision₁ = (some (some false) : Option (Option Bool)) ∧
    (degree collapse 1).f collision₂ = (some (some false) : Option (Option Bool)) ∧
    collision₁ ≠ collision₂ := by
  rw [readDegree]
  exact ⟨rfl, rfl, by decide⟩

example : ¬ IsIso (degree collapse 1) := by
  intro h
  let _ := h
  have hi : IsIso ((degree collapse 1).f) := T.forget.map_isIso (degree collapse 1)
  have hinj := (isIso_iff_bijective ((degree collapse 1).f)).mp hi |>.injective
  exact (by decide : collision₁ ≠ collision₂) (hinj (by rw [readDegree]; rfl))

private def liftedDegreeIso :
    emEvalAlgebra.obj ((emAugmented (pointed Bool false)).left.obj
      (Opposite.op (SimplexCategory.mk 2))) ≅
      emEvalAlgebra.obj ((emAugmented (pointed (ULift.{0} Bool) ⟨true⟩)).left.obj
        (Opposite.op (SimplexCategory.mk 2))) where
  hom := degree liftedIso.hom 2
  inv := degree liftedIso.inv 2
  hom_inv_id := by
    apply Monad.Algebra.Hom.ext
    rw [Monad.Algebra.comp_f, Monad.Algebra.id_f, readDegree, readDegree]
    have h := congrArg (fun f : pointed Bool false ⟶ pointed Bool false ↦ f.f)
      liftedIso.hom_inv_id
    rw [Monad.Algebra.comp_f, Monad.Algebra.id_f] at h
    change T.map ((monadPow T 2).map liftedIso.hom.f) ≫
      T.map ((monadPow T 2).map liftedIso.inv.f) =
        𝟙 (T.obj ((monadPow T 2).obj (pointed Bool false).A))
    rw [← T.map_comp, ← Functor.map_comp, h, (monadPow T 2).map_id]
    exact T.toFunctor.map_id _
  inv_hom_id := by
    apply Monad.Algebra.Hom.ext
    rw [Monad.Algebra.comp_f, Monad.Algebra.id_f, readDegree, readDegree]
    have h := congrArg
      (fun f : pointed (ULift.{0} Bool) ⟨true⟩ ⟶ pointed (ULift.{0} Bool) ⟨true⟩ ↦ f.f)
      liftedIso.inv_hom_id
    rw [Monad.Algebra.comp_f, Monad.Algebra.id_f] at h
    change T.map ((monadPow T 2).map liftedIso.inv.f) ≫
      T.map ((monadPow T 2).map liftedIso.hom.f) =
        𝟙 (T.obj ((monadPow T 2).obj (pointed (ULift.{0} Bool) ⟨true⟩).A))
    rw [← T.map_comp, ← Functor.map_comp, h, (monadPow T 2).map_id]
    exact T.toFunctor.map_id _

example : liftedDegreeIso.hom.f (some (some (some true))) =
    (some (some (some ⟨false⟩)) : Option (Option (Option (ULift.{0} Bool)))) := by
  change (degree flipUp 2).f (some (some (some true))) = _
  rw [readDegree]
  rfl

example : liftedDegreeIso.inv.f (some (some (some ⟨true⟩))) =
    (some (some (some false)) : Option (Option (Option Bool))) := by
  change (degree flipDown 2).f (some (some (some ⟨true⟩))) = _
  rw [readDegree]
  rfl

example : IsIso (degree liftedIso.hom 2) :=
  (isIso_emHom_eval_degree_iff liftedIso.hom 2).mpr inferInstance

end BarMorphismDegreeIsoTests
