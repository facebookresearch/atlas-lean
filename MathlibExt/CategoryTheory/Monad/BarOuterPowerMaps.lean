/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.Bar
public import Mathlib.Data.Fin.Basic

/-!
# Every bar insertion and multiplication under the outer power equation

The original monad powers are defined by composition on the source side.
Their actual successor equation identifies the same power with one outer
application of the monad. These equations carry every original raw unit
insertion and multiplication through that identification, including the
last position and degree zero. No replacement, model or comparison
equality is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.Monad.BarOuterPowerMaps

variable {C : Type u} [Category.{v} C]

/-- Every insertion before the last position is the original insertion
under the actual outer monad, with both power casts retained. -/
@[reassoc]
theorem etaAtPos_outer (T : Monad C) (n : ℕ) (i : Fin (n + 1)) (X : C) :
    etaAtPos T (n + 1) i.castSucc X ≫
        eqToHom (monadPow_succ_obj_eq T (n + 1) X) =
      eqToHom (monadPow_succ_obj_eq T n X) ≫ T.map (etaAtPos T n i X) := by
  induction n generalizing X with
  | zero =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      change T.map (T.η.app X) ≫ 𝟙 _ = 𝟙 _ ≫ T.map (T.η.app X)
      rw [Category.comp_id, Category.id_comp]
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · change (monadPow T (n + 2)).map (T.η.app X) ≫
            eqToHom (monadPow_succ_obj_eq T (n + 1) (T.obj X)) =
          eqToHom (monadPow_succ_obj_eq T (n + 1) X) ≫
            T.map ((monadPow T (n + 1)).map (T.η.app X))
        exact monadPow_succ_obj_eq_naturality T (n + 1) (T.η.app X)
      · change etaAtPos T (n + 1) j.castSucc (T.obj X) ≫
            eqToHom (monadPow_succ_obj_eq T (n + 1) (T.obj X)) =
          eqToHom (monadPow_succ_obj_eq T n (T.obj X)) ≫
            T.map (etaAtPos T n j (T.obj X))
        exact ih j (T.obj X)

/-- The last insertion is the literal original unit at the entire
remaining monad power, rather than a new unit witness. -/
@[reassoc]
theorem etaAtPos_last (T : Monad C) (n : ℕ) (X : C) :
    etaAtPos T n (Fin.last n) X ≫ eqToHom (monadPow_succ_obj_eq T n X) =
      T.η.app ((monadPow T n).obj X) := by
  induction n generalizing X with
  | zero =>
      change T.η.app X ≫ 𝟙 _ = T.η.app X
      rw [Category.comp_id]
  | succ n ih =>
      change etaAtPos T n (Fin.last n) (T.obj X) ≫
          eqToHom (monadPow_succ_obj_eq T n (T.obj X)) =
        T.η.app ((monadPow T n).obj (T.obj X))
      exact ih (T.obj X)

/-- Every multiplication before the last position is carried through
the same actual outer-power identification. -/
@[reassoc]
theorem muAtPos_outer (T : Monad C) (n : ℕ) (i : Fin n) (X : C) :
    muAtPos T (n + 1) i.castSucc X ≫ eqToHom (monadPow_succ_obj_eq T n X) =
      eqToHom (monadPow_succ_obj_eq T (n + 1) X) ≫ T.map (muAtPos T n i X) := by
  induction n generalizing X with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · change (monadPow T (n + 1)).map (T.μ.app X) ≫
            eqToHom (monadPow_succ_obj_eq T n (T.obj X)) =
          eqToHom (monadPow_succ_obj_eq T n (T.obj (T.obj X))) ≫
            T.map ((monadPow T n).map (T.μ.app X))
        exact monadPow_succ_obj_eq_naturality T n (T.μ.app X)
      · change muAtPos T (n + 1) j.castSucc (T.obj X) ≫
            eqToHom (monadPow_succ_obj_eq T n (T.obj X)) =
          eqToHom (monadPow_succ_obj_eq T (n + 1) (T.obj X)) ≫
            T.map (muAtPos T n j (T.obj X))
        exact ih j (T.obj X)

/-- The last multiplication is the original monad multiplication after
both complete original outer-power casts. -/
@[reassoc]
theorem muAtPos_last (T : Monad C) (n : ℕ) (X : C) :
    muAtPos T (n + 1) (Fin.last n) X ≫ eqToHom (monadPow_succ_obj_eq T n X) =
      eqToHom (monadPow_succ_obj_eq T (n + 1) X) ≫
        T.map (eqToHom (monadPow_succ_obj_eq T n X)) ≫
          T.μ.app ((monadPow T n).obj X) := by
  induction n generalizing X with
  | zero =>
      change T.μ.app X ≫ 𝟙 _ = 𝟙 _ ≫ T.map (𝟙 (T.obj X)) ≫ T.μ.app X
      rw [Functor.map_id, Category.comp_id, Category.id_comp, Category.id_comp]
  | succ n ih =>
      change muAtPos T (n + 1) (Fin.last n) (T.obj X) ≫
          eqToHom (monadPow_succ_obj_eq T n (T.obj X)) =
        eqToHom (monadPow_succ_obj_eq T (n + 1) (T.obj X)) ≫
          T.map (eqToHom (monadPow_succ_obj_eq T n (T.obj X))) ≫
            T.μ.app ((monadPow T n).obj (T.obj X))
      exact ih (T.obj X)

end CategoryTheory.Monad.BarOuterPowerMaps
