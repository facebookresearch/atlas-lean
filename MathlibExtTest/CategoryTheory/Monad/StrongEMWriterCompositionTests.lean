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
import Mathlib.Logic.Equiv.Basic

/-! Two permutations of the letters of a free monoid test the order of strong
base-change composition and the order of concatenation in the transported action. -/

noncomputable section

open CategoryTheory Monad

namespace StrongEMWriterCompositionTests

private abbrev Letter := Fin 3
private abbrev Log := FreeMonoid Letter
private abbrev W := Writer Log
private abbrev T : CategoryTheory.Monad Type := ofTypeMonad W
private abbrev F : Type ⥤ Type := 𝟭 Type

private def relabel (p : Equiv.Perm Letter) {X : Type} (w : W X) : W X :=
  WriterT.mk (w.run.1, FreeMonoid.map p w.run.2)

private theorem relabel_cancel (p : Equiv.Perm Letter) {X : Type} (w : W X) :
    relabel p.symm (relabel p w) = w := by
  have h : (p.symm : Letter → Letter) ∘ p = _root_.id := funext p.symm_apply_apply
  have hmap : (FreeMonoid.map p.symm).comp (FreeMonoid.map p) = MonoidHom.id Log := by
    rw [← FreeMonoid.map_comp, h, FreeMonoid.map_id]
  apply WriterT.ext
  exact congrArg (fun word : Log ↦ (w.run.1, word)) (DFunLike.congr_fun hmap w.run.2)

private def relabelIso (p : Equiv.Perm Letter) : F ⋙ T.toFunctor ≅ T.toFunctor ⋙ F :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := relabel p (X := X)
      invFun := relabel p.symm (X := X)
      left_inv := relabel_cancel p
      right_inv := relabel_cancel p.symm }) (fun _ ↦ rfl)

private def transport (p : Equiv.Perm Letter) : StrongEMBaseChange T T F where
  comparison := (relabelIso p).hom
  comparison_isIso := inferInstanceAs (IsIso (relabelIso p).hom)
  unit_app _ := rfl
  multiplication_app X := by
    apply ConcreteCategory.hom_ext
    intro w
    change W (W X) at w
    change (WriterT.mk (w.run.1.run.1, FreeMonoid.map p (w.run.2 * w.run.1.run.2)) : W X) =
      (WriterT.mk (w.run.1.run.1, FreeMonoid.map p w.run.2 * FreeMonoid.map p w.run.1.run.2) : W X)
    rw [map_mul]

private abbrev first := transport (Equiv.swap (0 : Letter) 1)
private abbrev second := transport (Equiv.swap (1 : Letter) 2)
private abbrev source := T.free.obj ℕ
private abbrev direct := (first.comp second).lift
private abbrev successive := first.lift ⋙ second.lift
private abbrev compare := first.liftCompIso second
private abbrev comparison := compare.hom.app source
private abbrev log := FreeMonoid.ofList (α := Letter)
private def read (w : W ℕ) : ℕ × List Letter := (w.run.1, w.run.2.toList)

private abbrev value : W ℕ := WriterT.mk (7, log [0, 1, 2])

-- Each actual comparison changes a different pair of letters of the same word.
example : read (first.comparison.app ℕ value) = (7, [1, 0, 2]) := rfl
example : read (second.comparison.app ℕ value) = (7, [0, 2, 1]) := rfl

private abbrev advance : (ℕ : Type) ⟶ ℕ := ↾fun n ↦ n + 10
private abbrev advanceFree := T.free.map advance

-- A nonidentity carrier map is evaluated along both routes of the compositor.
example : read ((direct.map advanceFree ≫ comparison).f value) = (17, [0, 1, 2]) := rfl
example : read ((comparison ≫ successive.map advanceFree).f value) = (17, [0, 1, 2]) := rfl

private abbrev nested : W (W ℕ) := WriterT.mk (WriterT.mk (19, log [2, 2]), log [0, 1, 2])

-- Both actual actions prepend the twice-relabeled outer word to the unchanged inner word.
example : read (((direct.obj source).a ≫ comparison.f) nested) = (19, [1, 2, 0, 2, 2]) := rfl
example : read ((T.map comparison.f ≫ (successive.obj source).a) nested) =
    (19, [1, 2, 0, 2, 2]) := rfl

-- Reversing the comparisons changes the relabeling, independently of concatenation order.
private abbrev reversed := ((second.comp first).lift.obj source).a

example : read (reversed nested) = (19, [2, 0, 1, 2, 2]) := rfl
example : (read (((direct.obj source).a ≫ comparison.f) nested)).2 ≠
    (read (reversed nested)).2 := by
  change ([1, 2, 0, 2, 2] : List Letter) ≠ [2, 0, 1, 2, 2]
  decide

example : (read ((T.map comparison.f ≫ (successive.obj source).a) nested)).2 ≠
    ([2, 2] ++ [1, 2, 0]) := by
  change ([1, 2, 0, 2, 2] : List Letter) ≠ [2, 2, 1, 2, 0]
  decide

end StrongEMWriterCompositionTests
