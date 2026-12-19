/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monad.KleisliEilenbergMoore
import all MathlibExt.CategoryTheory.Monad.KleisliBaseChange
import all MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.Monad.Writer
import Mathlib.Logic.Equiv.Basic

/-! The compared Kleisli free-algebra maps relabel the incoming word and append the
word emitted by a separate effectful arrow. The order of these two words matters. -/

noncomputable section

open CategoryTheory Monad

namespace KleisliWriterFreeMapTests

private abbrev Letter := Fin 3
private abbrev Log := FreeMonoid Letter
private abbrev W := Writer Log
private abbrev T : CategoryTheory.Monad Type := ofTypeMonad W
private abbrev F : Type ⥤ Type := 𝟭 Type
private abbrev cycle : Equiv.Perm Letter := (Equiv.swap (0 : Letter) 1).trans (Equiv.swap 1 2)

private def relabel (p : Equiv.Perm Letter) {X : Type} (w : W X) : W X :=
  WriterT.mk (w.run.1, FreeMonoid.map p w.run.2)

private theorem relabel_cancel (p : Equiv.Perm Letter) {X : Type} (w : W X) :
    relabel p.symm (relabel p w) = w := by
  have h : (p.symm : Letter → Letter) ∘ p = _root_.id := funext p.symm_apply_apply
  have hmap : (FreeMonoid.map p.symm).comp (FreeMonoid.map p) = MonoidHom.id Log := by
    rw [← FreeMonoid.map_comp, h, FreeMonoid.map_id]
  apply WriterT.ext
  exact congrArg (fun word : Log ↦ (w.run.1, word)) (DFunLike.congr_fun hmap w.run.2)

private def relabelIso : F ⋙ T.toFunctor ≅ T.toFunctor ⋙ F :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := relabel cycle (X := X)
      invFun := relabel cycle.symm (X := X)
      left_inv := relabel_cancel cycle
      right_inv := relabel_cancel cycle.symm }) (fun _ ↦ rfl)

private def transport : StrongEMBaseChange T T F where
  comparison := relabelIso.hom
  comparison_isIso := inferInstanceAs (IsIso relabelIso.hom)
  unit_app _ := rfl
  multiplication_app X := by
    apply ConcreteCategory.hom_ext
    intro w
    change W (W X) at w
    let p := FreeMonoid.map cycle
    change (WriterT.mk (w.run.1.run.1, p (w.run.2 * w.run.1.run.2)) : W X) =
      (WriterT.mk (w.run.1.run.1, p w.run.2 * p w.run.1.run.2) : W X)
    rw [map_mul]

private theorem transportIso_eq : transport.comparisonIso = relabelIso := Iso.ext rfl

private abbrev X := Kleisli.mk T Bool
private abbrev Y := Kleisli.mk T ℕ
private abbrev log := FreeMonoid.ofList (α := Letter)
private def read (w : W ℕ) : ℕ × List Letter := (w.run.1, w.run.2.toList)

private def emit (b : Bool) : W ℕ :=
  if b then WriterT.mk (17, log [0, 2]) else WriterT.mk (29, log [1, 0, 1])

private def writeStep : X ⟶ Y := ⟨↾emit⟩
private abbrev transportedStep := transport.kleisliFunctor.map writeStep
private abbrev freeAfterTransport := (kleisliToFreeAlgebra T).map transportedStep

private abbrev viaTarget :=
  (transport.kleisliFunctor ⋙ kleisliToFreeAlgebra T).map writeStep ≫
    transport.kleisliToFreeAlgebraIso.hom.app Y

private abbrev viaSource :=
  transport.kleisliToFreeAlgebraIso.hom.app X ≫
    (kleisliToFreeAlgebra T ⋙ transport.lift).map writeStep

private abbrev first : W Bool := WriterT.mk (true, log [0, 1, 2])
private abbrev second : W Bool := WriterT.mk (false, log [2, 0])

-- The transported arrow emits the inverse-relabeled word before the target comparison.
example : read (transportedStep.of true) = (17, [1, 0]) := by
  change read ((writeStep.of ≫ transport.comparisonIso.inv.app ℕ) true) = _
  rw [transportIso_eq]
  rfl

private theorem targetRead (w : W Bool) : viaTarget.f w =
    relabel cycle (WriterT.mk ((emit w.run.1).run.1,
      w.run.2 * (relabel cycle.symm (emit w.run.1)).run.2)) := by
  change relabel cycle (freeAfterTransport.f w) = _
  change relabel cycle ((T.map (writeStep.of ≫ transport.comparisonIso.inv.app ℕ) ≫
    T.μ.app ℕ) w) = _
  rw [transportIso_eq]
  rfl

example : read (viaTarget.f first) = (17, [2, 0, 1, 0, 2]) := by
  rw [targetRead]
  rfl

example : read (viaTarget.f second) = (29, [1, 2, 1, 0, 1]) := by
  rw [targetRead]
  rfl

example : read (viaSource.f first) = (17, [2, 0, 1, 0, 2]) := rfl
example : read (viaSource.f second) = (29, [1, 2, 1, 0, 1]) := rfl

-- Putting the newly emitted word first would change the readback.
example : (read (viaSource.f first)).2 ≠ ([0, 2] ++ [2, 0, 1]) := by
  change ([2, 0, 1, 0, 2] : List Letter) ≠ [0, 2, 2, 0, 1]
  decide

end KleisliWriterFreeMapTests
