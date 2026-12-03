/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Monoidal.TensorPowerFunctor
public import MathlibExt.CategoryTheory.Monad.CrossPowerTransport
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Field.Rat
public import Mathlib.CategoryTheory.Monad.Types

/-!
# Concrete head-tail, monad-power and nonidentity monoidal-functor transport

Distinguishable Bool factors fix which end the head-tail coordinate removes and where a
chosen element is prepended. The option comparison across the identity functor respects
actual unit insertions. The free rational-module functor is a genuinely different target:
its power-one comparison sends the basis element of (unit,true) to 1 tensor the basis of true.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open TensorPower
open scoped TensorProduct

namespace MathlibExtTest.CategoryTheory.Monoidal.TensorPowerTransportClients

example : (tensorPowObjOneIso (C := Type) Bool).hom (PUnit.unit, true) = true := rfl
example : (tensorPowObjTwoIso (C := Type) Bool).hom ((PUnit.unit, true), false) =
    (true, false) := rfl

example : (tensorPowObjHeadTailIso (C := Type) Bool 0).hom
    ((PUnit.unit, true), false) = (true, (PUnit.unit, false)) := rfl
example : (tensorPowObjHeadTailIso (C := Type) Bool 1).hom
    (((PUnit.unit, true), false), false) = (true, ((PUnit.unit, false), false)) := rfl

example : (tensorPowObjHeadTailIso (C := Type) Bool 1).hom
    (((PUnit.unit, true), false), false) ≠ (false, ((PUnit.unit, true), false)) := by
  change ((true, ((PUnit.unit, false), false)) : Bool × ((PUnit × Bool) × Bool)) ≠
    (false, ((PUnit.unit, true), false))
  decide

/-- The chosen element to prepend is true. -/
def u : 𝟙_ Type ⟶ Bool := ↾fun _ => true

example : tensorPowPrependMap u 0 (PUnit.unit, false) =
    ((PUnit.unit, true), false) := rfl
example : tensorPowPrependMap u 1 ((PUnit.unit, false), true) =
    (((PUnit.unit, true), false), true) := rfl

example : (tensorPowObjRightSuccIso (C := Type) Bool 2).inv (true, false, true) =
    (((PUnit.unit, true), false), true) := rfl

/-- The option monad. -/
abbrev T : Monad Type := ofTypeMonad Option

/-- The standard identity-functor intertwiner uses the actual functor unitors. -/
def e : T.toFunctor ⋙ 𝟭 Type ≅ 𝟭 Type ⋙ T.toFunctor :=
  Functor.rightUnitor T.toFunctor ≪≫ (Functor.leftUnitor T.toFunctor).symm

private lemma e_hom_app (X : Type) : e.hom.app X = 𝟙 (T.obj X) := by
  change 𝟙 (T.obj X) ≫ 𝟙 (T.obj X) = 𝟙 (T.obj X)
  exact Category.id_comp _

private lemma cross_identity_hom (n : ℕ) (X : Type) :
    (Monad.crossMonadPowerIso T T (𝟭 Type) e n X).hom =
      𝟙 ((Monad.monadPow T n).obj X) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
      change (Monad.crossMonadPowerIso T T (𝟭 Type) e n (T.obj X)).hom ≫
        (Monad.monadPow T n).map (e.hom.app X) = 𝟙 _
      rw [ih, e_hom_app]
      exact (Category.id_comp _).trans ((Monad.monadPow T n).map_id (T.obj X))

example : (Monad.crossMonadPowerIso T T (𝟭 Type) e 2 Bool).hom
    (some none : Option (Option Bool)) = some none := by
  have h := congrArg
    (fun f : Option (Option Bool) ⟶ Option (Option Bool) => f (some none))
    (cross_identity_hom 2 Bool)
  exact h.trans (CategoryTheory.id_apply _)

example : (𝟭 Type).map (Monad.etaAtPos T 1 0 Bool) ≫
      (Monad.crossMonadPowerIso T T (𝟭 Type) e 2 Bool).hom =
    (Monad.crossMonadPowerIso T T (𝟭 Type) e 1 Bool).hom ≫
      Monad.etaAtPos T 1 0 Bool :=
  Monad.crossMonadPowerIso_etaAtPos T T (𝟭 Type) e
    (fun X => by
      change T.η.app X ≫ e.hom.app X = T.η.app X
      rw [e_hom_app]
      exact Category.comp_id _) 1 0 Bool

example : (mapTensorPowObjIso (ModuleCat.free ℚ) Bool 0).hom
    (ModuleCat.freeMk PUnit.unit) = (1 : ℚ) := by
  change Functor.OplaxMonoidal.η (ModuleCat.free ℚ) (ModuleCat.freeMk PUnit.unit) = 1
  simp

example : (mapTensorPowObjIso (ModuleCat.free ℚ) Bool 1).hom
    (ModuleCat.freeMk (PUnit.unit, true)) =
      (1 : ℚ) ⊗ₜ[ℚ] ModuleCat.freeMk true := by
  change (Functor.OplaxMonoidal.δ (ModuleCat.free ℚ) PUnit Bool ≫
    (Functor.OplaxMonoidal.η (ModuleCat.free ℚ) ⊗ₘ 𝟙 _))
      (ModuleCat.freeMk (PUnit.unit, true)) = _
  simp
  exact congrArg (fun z : ℚ => z ⊗ₜ[ℚ] ModuleCat.freeMk true)
    (ModuleCat.free_η_freeMk (R := ℚ) PUnit.unit)

end MathlibExtTest.CategoryTheory.Monoidal.TensorPowerTransportClients
