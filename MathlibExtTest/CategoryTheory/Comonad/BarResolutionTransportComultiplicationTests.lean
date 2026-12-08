/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Comonad.BarResolutionTransport
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-! A Store automorphism that fixes the lookup at the stored position need not preserve
comultiplication. Comultiplication stores a new position at every outer lookup index, so
permuting those indices can change the inner stored position. -/

noncomputable section

open CategoryTheory Opposite Comonad SimplicialObject.Augmented

namespace BarResolutionTransportComultiplicationTests

private abbrev I := Fin 3
private abbrev store : Comonad Type := (Types.tensorProductAdjunction I).toComonad
private abbrev F : Type ⥤ Type := 𝟭 Type

private def shuffle (pos : I) : I ≃ I := Equiv.swap (pos + 1) (pos + 2)

private theorem shuffle_fixed (pos : I) : shuffle pos pos = pos := by
  have h : ∀ i : I, shuffle i i = i := by decide
  exact h pos

private theorem shuffle_twice (pos i : I) : shuffle pos (shuffle pos i) = i := by
  have h : ∀ p j : I, shuffle p (shuffle p j) = j := by decide
  exact h pos i

private def reindex : store.toFunctor ⋙ F ≅ F ⋙ store.toFunctor :=
  NatIso.ofComponents (fun X ↦
    { hom := ↾fun x : I × (I ⟶ X) ↦ (x.1, ↾fun i ↦ x.2 (shuffle x.1 i))
      inv := ↾fun x : I × (I ⟶ X) ↦ (x.1, ↾fun i ↦ x.2 (shuffle x.1 i))
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        intro x
        change I × (I ⟶ X) at x
        apply Prod.ext
        · rfl
        · apply ConcreteCategory.hom_ext
          intro i
          change x.2 (shuffle x.1 (shuffle x.1 i)) = x.2 i
          rw [shuffle_twice]
      inv_hom_id := by
        apply ConcreteCategory.hom_ext
        intro x
        change I × (I ⟶ X) at x
        apply Prod.ext
        · rfl
        · apply ConcreteCategory.hom_ext
          intro i
          change x.2 (shuffle x.1 (shuffle x.1 i)) = x.2 i
          rw [shuffle_twice] }) (fun _ ↦ rfl)

example : ∀ X, reindex.hom.app X ≫ store.ε.app (F.obj X) = F.map (store.ε.app X) := by
  intro X
  apply ConcreteCategory.hom_ext
  intro x
  change I × (I ⟶ X) at x
  change x.2 (shuffle x.1 x.1) = x.2 x.1
  rw [shuffle_fixed]

private abbrev firstPath (X : Type) :
    (I × (I ⟶ X) : Type) ⟶ (I × (I ⟶ (I × (I ⟶ X))) : Type) :=
  F.map (store.δ.app X) ≫ reindex.hom.app (store.obj X) ≫ store.map (reindex.hom.app X)

private abbrev secondPath (X : Type) :
    (I × (I ⟶ X) : Type) ⟶ (I × (I ⟶ (I × (I ⟶ X))) : Type) :=
  reindex.hom.app X ≫ store.δ.app (F.obj X)

private abbrev firstInput : I × (I ⟶ ℕ) := (0, ↾fun i ↦ i.val)
private abbrev secondInput : I × (I ⟶ ℕ) := (1, ↾fun i ↦ if i = 0 then 11 else
  if i = 1 then 23 else 37)

-- Reading the inner store at outer lookup index one distinguishes the stored positions.
example : (((firstPath ℕ) firstInput).2 1).1 = 2 := rfl
example : (((secondPath ℕ) firstInput).2 1).1 = 1 := rfl

-- The two inner lookups also differ at a fixed index, even with the outer position varied.
example : (((firstPath ℕ) secondInput).2 2).1 = 0 ∧
    (((firstPath ℕ) secondInput).2 2).2 1 = 37 := ⟨rfl, rfl⟩
example : (((secondPath ℕ) secondInput).2 2).1 = 2 ∧
    (((secondPath ℕ) secondInput).2 2).2 1 = 23 := ⟨rfl, rfl⟩

example : firstPath ℕ ≠ secondPath ℕ := by
  intro eq
  have observation := congrArg (fun f : (I × (I ⟶ ℕ) : Type) ⟶
      (I × (I ⟶ (I × (I ⟶ ℕ))) : Type) ↦ ((f firstInput).2 1).1) eq
  exact (by decide : (2 : I) ≠ 1) observation

end BarResolutionTransportComultiplicationTests
