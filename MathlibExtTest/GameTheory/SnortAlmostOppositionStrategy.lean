/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SnortAlmostOppositionStrategy

open MetaMathlibExt

-- Deleting the only vertex leaves an empty graph; the opposition condition is vacuous.
example : SnortFirstPlayerWins (⊥ : SimpleGraph (Fin 1)) := by
  apply snortFirstPlayerWins_of_isAlmostOpposable
  refine ⟨0, Set.univ, Set.mem_univ _, ?_, SimpleGraph.Iso.refl, ?_⟩
  · intro x _
    exact Set.mem_insert_iff.mpr (Or.inl (Subsingleton.elim x 0))
  · intro x
    exact (x.property (Set.mem_univ _)).elim

example : SnortFirstPlayerWins (⊥ : SimpleGraph (Fin 1)) := by
  unfold SnortFirstPlayerWins
  decide

-- A five-vertex path. The middle is `none`; `some (b, true)` is the inner vertex
-- of arm `b`, and `some (b, false)` is its endpoint.
private def pathRel : Option (Bool × Bool) → Option (Bool × Bool) → Prop
  | none, some y => y.2 = true
  | some x, some y => x.1 = y.1
  | _, _ => False

private def path : SimpleGraph (Option (Bool × Bool)) := SimpleGraph.fromRel pathRel

local instance (x y : Option (Bool × Bool)) : Decidable (pathRel x y) := by
  cases x <;> cases y <;> unfold pathRel <;> infer_instance

local instance : DecidableRel path.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (pathRel x y ∨ pathRel y x)))

private def outside : Set (Option (Bool × Bool)) := {none}ᶜ

private def arms : ↥outside ≃ Bool × Bool where
  toFun x := x.1.get (by
    cases hx : x.1 with
    | none => exact (x.2 (Set.mem_singleton_iff.mpr hx)).elim
    | some p => rfl)
  invFun p := ⟨some p, by simp [outside]⟩
  left_inv x := by
    apply Subtype.ext
    cases hx : x.1 with
    | none => exact (x.2 (Set.mem_singleton_iff.mpr hx)).elim
    | some p => simp [hx]
  right_inv _ := rfl

private def swapArms : Equiv.Perm ↥outside :=
  (arms.trans (((show Function.Involutive Bool.not from Bool.not_not).toPerm Bool.not).prodCongr
    (Equiv.refl Bool))).trans arms.symm

private theorem swapArms_adj (x y : ↥outside) :
    (path.induce outside).Adj (swapArms x) (swapArms y) ↔ (path.induce outside).Adj x y := by
  obtain ⟨a, rfl⟩ := arms.symm.surjective x
  obtain ⟨b, rfl⟩ := arms.symm.surjective y
  have h : ∀ a b : Bool × Bool,
      path.Adj (some (!a.1, a.2)) (some (!b.1, b.2)) ↔ path.Adj (some a) (some b) := by decide
  exact h a b

private def opposition : path.induce outside ≃g path.induce outside := ⟨swapArms, swapArms_adj _ _⟩

private theorem path_almostOpposable : IsAlmostOpposable path := by
  refine ⟨none, {none}, rfl, ?_, opposition, ?_⟩
  · intro x hx
    exact Set.mem_insert_iff.mpr (Or.inl hx)
  · intro x
    obtain ⟨a, rfl⟩ := arms.symm.surjective x
    have h : ∀ a : Bool × Bool,
        (!(!a.1), a.2) = a ∧ (!a.1, a.2) ≠ a ∧
          ¬ path.Adj (some a) (some (!a.1, a.2)) := by decide
    exact ⟨congrArg arms.symm (h a).1, fun he => (h a).2.1 (arms.symm.injective he), (h a).2.2⟩

example : SnortFirstPlayerWins path :=
  snortFirstPlayerWins_of_isAlmostOpposable _ path_almostOpposable

-- Independently compute the position just after the opening. An endpoint is a legal
-- second-player move, so the losing result here requires a reply rather than no move.
example : ¬ path.Adj (some (false, false)) none := by decide

example : snortMoverWins path 4 ∅ {none} = false := by decide

example : snortMoverWins path 3 {none} {some (false, false)} = true := by decide

example : SnortFirstPlayerWins path := by
  unfold SnortFirstPlayerWins
  decide
