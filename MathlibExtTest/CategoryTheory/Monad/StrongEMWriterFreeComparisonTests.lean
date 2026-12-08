/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.Monad.Writer

/-! Strong base change of writer algebras can relabel the log while preserving its order.
The free algebra comparison intertwines concatenation with the relabeled action. -/

noncomputable section

open CategoryTheory Monad

namespace StrongEMWriterFreeComparisonTests

private abbrev Log := FreeMonoid Bool
private abbrev W := Writer Log
private abbrev T : CategoryTheory.Monad Type := ofTypeMonad W
private abbrev F : Type ⥤ Type := 𝟭 Type

private abbrev flipLog := FreeMonoid.map Bool.not

private theorem flipLog_twice (w : Log) : flipLog (flipLog w) = w := by
  have h : (Bool.not ∘ Bool.not) = _root_.id := by funext b; cases b <;> rfl
  have e : flipLog.comp flipLog = MonoidHom.id Log := by
    rw [← FreeMonoid.map_comp, h, FreeMonoid.map_id]
  exact DFunLike.congr_fun e w

private def relabel {X : Type} (w : W X) : W X :=
  WriterT.mk (w.run.1, flipLog w.run.2)

private theorem relabel_twice {X : Type} (w : W X) : relabel (relabel w) = w := by
  apply WriterT.ext
  change (w.run.1, flipLog (flipLog w.run.2)) = (w.run.1, w.run.2)
  rw [flipLog_twice]

private def writerIso : F ⋙ T.toFunctor ≅ T.toFunctor ⋙ F :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := relabel (X := X)
      invFun := relabel (X := X)
      left_inv := relabel_twice (X := X)
      right_inv := relabel_twice (X := X) })
    (fun _ ↦ rfl)

private def transport : StrongEMBaseChange T T F where
  comparison := writerIso.hom
  comparison_isIso := inferInstanceAs (IsIso writerIso.hom)
  unit_app _ := rfl
  multiplication_app X := by
    apply ConcreteCategory.hom_ext
    intro w
    change W (W X) at w
    change (WriterT.mk (w.run.1.run.1, flipLog (w.run.2 * w.run.1.run.2)) : W X) =
      (WriterT.mk (w.run.1.run.1, flipLog w.run.2 * flipLog w.run.1.run.2) : W X)
    rw [map_mul]

private abbrev freeSource := T.free.obj ℕ
private abbrev freeTarget := transport.lift.obj (T.free.obj ℕ)
private abbrev comparison : freeSource ⟶ freeTarget := transport.freeIso.hom.app ℕ
private abbrev inverse : freeTarget ⟶ freeSource := transport.freeIso.inv.app ℕ

private def log (xs : List Bool) : Log := FreeMonoid.ofList xs
private def read (w : W ℕ) : ℕ × List Bool := (w.run.1, w.run.2.toList)
private abbrev value₁ : W ℕ := WriterT.mk (7, log [true, true, false])
private abbrev value₂ : W ℕ := WriterT.mk (19, log [false, true, false])

example : read (comparison.f value₁) = (7, [false, false, true]) := rfl

private theorem comparisonIso_eq : transport.comparisonIso = writerIso := Iso.ext rfl

example : read (inverse.f value₂) = (19, [true, false, true]) := by
  change read ((transport.comparisonIso.app ℕ).inv value₂) = _
  rw [comparisonIso_eq]
  rfl

-- The two logs are nonempty and read in outer-before-inner order.
private abbrev nested₁ : W (W ℕ) := WriterT.mk (WriterT.mk (7, log [false]), log [true, true])
private abbrev nested₂ : W (W ℕ) := WriterT.mk (WriterT.mk (19, log [true]), log [false, false])

example : read ((freeSource.a ≫ comparison.f) nested₁) = (7, [false, false, true]) ∧
    read ((freeSource.a ≫ comparison.f) nested₂) = (19, [true, true, false]) := ⟨rfl, rfl⟩

example : read ((T.map comparison.f ≫ freeTarget.a) nested₁) = (7, [false, false, true]) ∧
    read ((T.map comparison.f ≫ freeTarget.a) nested₂) = (19, [true, true, false]) := ⟨rfl, rfl⟩

-- Reversing the two logs changes the observation, so this does not test only total length.
example : (read ((freeSource.a ≫ comparison.f) nested₁)).2 ≠ [true, false, false] := by
  change [false, false, true] ≠ [true, false, false]
  decide

-- A nonidentity free map changes the value and leaves its log intact under both forgetful routes.
private abbrev advance : (ℕ : Type) ⟶ ℕ := ↾fun n ↦ n + 10
private abbrev freeAdvance := T.free.map advance

example : read (((transport.lift ⋙ T.forget).map freeAdvance) value₁) = (17, [true, true, false]) :=
  rfl

example : read (((T.forget ⋙ F).map freeAdvance) value₁) = (17, [true, true, false]) := rfl

example : T.map comparison.f ≫ freeTarget.a = freeSource.a ≫ comparison.f := comparison.h
example : transport.lift ⋙ T.forget = T.forget ⋙ F := transport.lift_comp_forget

end StrongEMWriterFreeComparisonTests
