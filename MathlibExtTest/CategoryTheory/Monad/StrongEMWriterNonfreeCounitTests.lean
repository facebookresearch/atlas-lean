/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.Monad.Writer
import Mathlib.Data.Fintype.Card

/-! The parity action on Boolean values gives a nonfree writer algebra. Relabeling a word
changes the free comparison without changing the parity used by either adjunction counit path. -/

noncomputable section

open CategoryTheory

namespace StrongEMWriterNonfreeCounitTests

private abbrev Log := FreeMonoid Bool
private abbrev W := Writer Log
private abbrev T : CategoryTheory.Monad Type := ofTypeMonad W
private abbrev F : Type ⥤ Type := 𝟭 Type
private abbrev flipLog := FreeMonoid.map Bool.not

private theorem flipLog_twice (w : Log) : flipLog (flipLog w) = w := by
  have h : (Bool.not ∘ Bool.not) = id := by funext b; cases b <;> rfl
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
      right_inv := relabel_twice (X := X) }) (fun _ ↦ rfl)

private def transport : Monad.StrongEMBaseChange T T F where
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

private def toggle (n : ℕ) (b : Bool) : Bool := if n % 2 = 0 then b else !b

private theorem toggle_add (n m : ℕ) (b : Bool) :
    toggle (n + m) b = toggle n (toggle m b) := by
  by_cases hn : n % 2 = 0 <;> by_cases hm : m % 2 = 0
  · have h : (n + m) % 2 = 0 := by omega
    simp [toggle, hn, hm, h]
  · have h : (n + m) % 2 ≠ 0 := by omega
    simp [toggle, hn, hm, h]
  · have h : (n + m) % 2 ≠ 0 := by omega
    simp [toggle, hn, hm, h]
  · have h : (n + m) % 2 = 0 := by omega
    simp [toggle, hn, hm, h]

private def parityAlgebra : T.Algebra where
  A := Bool
  a := ↾fun w : W Bool ↦ toggle w.run.2.toList.length w.run.1
  unit := by
    apply ConcreteCategory.hom_ext
    intro b
    rfl
  assoc := by
    apply ConcreteCategory.hom_ext
    intro w
    change W (W Bool) at w
    change toggle (w.run.2 * w.run.1.run.2).toList.length w.run.1.run.1 =
      toggle w.run.2.toList.length (toggle w.run.1.run.2.toList.length w.run.1.run.1)
    rw [FreeMonoid.toList_mul, List.length_append, toggle_add]

private abbrev twoLetters : Log := FreeMonoid.ofList [true, false]

/-- A free writer algebra containing a value also contains values with at least three distinct
log lengths. They cannot inject into the Boolean carrier. -/
example (X : Type) : IsEmpty (T.free.obj X ≅ parityAlgebra) := ⟨fun e ↦ by
  let value : W X := e.inv.f false
  let command (i : Fin 3) : W X :=
    WriterT.mk (value.run.1, FreeMonoid.ofList (List.replicate i.val true))
  have hCommand : Function.Injective command := by
    intro i j h
    apply Fin.ext
    have hLength := congrArg (fun w : W X ↦ w.run.2.toList.length) h
    simpa [command] using hLength
  let forward (w : W X) : Bool := e.hom.f w
  have hForward : Function.Injective forward := by
    have hInverse (w : W X) : e.inv.f (forward w) = w :=
      congrArg (fun a : T.free.obj X ⟶ T.free.obj X ↦ a.f w) e.hom_inv_id
    exact Function.LeftInverse.injective hInverse
  have hCard := Fintype.card_le_of_injective (forward ∘ command) (hForward.comp hCommand)
  have hImpossible : (3 : ℕ) ≤ 2 := by simpa only [Fintype.card_fin, Fintype.card_bool] using hCard
  omega⟩

private abbrev B := transport.lift.obj parityAlgebra
private abbrev comparison := transport.freeIso.hom.app Bool
private abbrev viaSource := comparison ≫ transport.lift.map (T.adj.counit.app parityAlgebra)
private abbrev viaTarget := T.adj.counit.app B

private abbrev odd : W Bool := WriterT.mk (true, FreeMonoid.ofList [true, false, true])
private abbrev even : W Bool := WriterT.mk (true, twoLetters)
private abbrev other : W Bool := WriterT.mk (false, FreeMonoid.ofList [false])

private def readLog (w : W Bool) : List Bool := w.run.2.toList

-- The intermediate free comparison really changes the word, although parity cannot see it.
example : readLog (comparison.f odd) = [false, true, false] := rfl

example : viaSource.f odd = false ∧ viaSource.f even = true ∧ viaSource.f other = true :=
  ⟨rfl, rfl, rfl⟩

example : viaTarget.f odd = false ∧ viaTarget.f even = true ∧ viaTarget.f other = true :=
  ⟨rfl, rfl, rfl⟩

end StrongEMWriterNonfreeCounitTests
