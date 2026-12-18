/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.DToDGames
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.KeyTheorems.DToDGames

open MetaMathlibExt.Complexity.KeyTheorems.UniqueGamesConjecture

/-! ### The value of a game -/

/-- A game without edges has no value. -/
example {U V L R : ℕ} (G : LabelCoverGame U V L R) (h : G.edgeCount = 0) :
    dToDGames_wanted.value G = none := by
  cases hv : dToDGames_wanted.value G with
  | none => rfl
  | some q => exact absurd ((dToDGames_wanted.value_spec G q).1 hv).1 (by omega)

-- One left vertex with no label to take, one right vertex, and one edge.
private def noLabelGame : LabelCoverGame 1 1 0 1 where
  edgeCount := 1
  left _ := 0
  right _ := 0
  constraint _ := Set.univ

/-- A game with an edge but no labelling of its left vertex has no value. -/
example : dToDGames_wanted.value noLabelGame = none := by
  cases hv : dToDGames_wanted.value noLabelGame with
  | none => rfl
  | some q =>
    obtain ⟨-, ⟨l, -, -⟩, -⟩ := (dToDGames_wanted.value_spec _ q).1 hv
    exact (l 0).elim0

-- One edge between one left and one right vertex, whose constraint is the graph of the swap of
-- the two labels.
private def swapGame : LabelCoverGame 1 1 2 2 where
  edgeCount := 1
  left _ := 0
  right _ := 0
  constraint _ := {ab | ab.1 ≠ ab.2}

/-- The swap game has value `1`: the labels `0` and `1` satisfy its edge. -/
example : dToDGames_wanted.value swapGame = some 1 := by
  rw [dToDGames_wanted.value_spec]
  refine ⟨by decide, ⟨fun _ => 0, fun _ => 1, ?_⟩, ?_⟩
  · simp [satisfiedFraction, swapGame]
  · rintro s ⟨l, r, rfl⟩
    have h := Finite.card_subtype_le fun e : Fin swapGame.edgeCount =>
      (l (swapGame.left e), r (swapGame.right e)) ∈ swapGame.constraint e
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    simp only [satisfiedFraction, swapGame, Nat.cast_one, div_one] at h ⊢
    exact_mod_cast h

-- Two parallel edges between one left and one right vertex, with one left label and two right
-- labels: the edge `e` asks for the right label `e`.
private def splitGame : LabelCoverGame 1 1 1 2 where
  edgeCount := 2
  left _ := 0
  right _ := 0
  constraint e := {ab | ab.2 = e}

/-- Every labelling of the split game satisfies exactly one of its two parallel edges, so its
value is `1 / 2`. -/
example : dToDGames_wanted.value splitGame = some (1 / 2) := by
  have half : ∀ (l : Fin 1 → Fin 1) (r : Fin 1 → Fin 2),
      satisfiedFraction splitGame l r = 1 / 2 := by
    intro l r
    have h : Nat.card {e : Fin splitGame.edgeCount //
        (l (splitGame.left e), r (splitGame.right e)) ∈ splitGame.constraint e} = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => Subtype.ext (x.2.symm.trans y.2)⟩,
        ⟨⟨r 0, rfl⟩⟩⟩
    rw [satisfiedFraction, h]
    norm_num [splitGame]
  rw [dToDGames_wanted.value_spec]
  refine ⟨by decide, ⟨fun _ => 0, fun _ => 0, half _ _⟩, ?_⟩
  rintro s ⟨l, r, rfl⟩
  exact (half l r).le

/-! ### d-to-d games and 2-to-2 constraints -/

/-- The swap game is a unique game: the list `[1, 0]` encodes its constraint, so it is a 1-to-1
game whose constraint is the graph of a bijection. -/
example : dToDGames_wanted.isDToD 1 swapGame ∧ ∀ e : Fin swapGame.edgeCount,
    ∃ π : Equiv.Perm (Fin 2), ∀ a b : Fin 2, (a, b) ∈ swapGame.constraint e ↔ π a = b := by
  refine (dToDGames_wanted.unique_spec swapGame).1 ⟨fun _ => [1, 0], ?_, fun e a b => ?_⟩
  · unfold IsUniqueGame
    decide
  · fin_cases a <;> fin_cases b <;> simp [swapGame]

-- One edge between one left and one right vertex, whose constraint relates every pair of the two
-- labels.
private def completeGame : LabelCoverGame 1 1 2 2 where
  edgeCount := 1
  left _ := 0
  right _ := 0
  constraint _ := Set.univ

/-- The complete constraint on two labels has both degrees `2`: it is 2-to-2, not 1-to-1. -/
example : dToDGames_wanted.isDToD 2 completeGame ∧ ¬ dToDGames_wanted.isDToD 1 completeGame := by
  have hdeg : ∀ (e : Fin completeGame.edgeCount) (a : Fin 2),
      Nat.card {b : Fin 2 // (a, b) ∈ completeGame.constraint e} = 2 ∧
        Nat.card {b : Fin 2 // (b, a) ∈ completeGame.constraint e} = 2 := by
    intro e a
    simp [completeGame]
  rw [dToDGames_wanted.dToD_spec, dToDGames_wanted.dToD_spec]
  refine ⟨⟨rfl, fun e a => (hdeg e a).1.le, fun e b => (hdeg e b).2.le⟩, fun h => ?_⟩
  have := h.2.1 ⟨0, by decide⟩ 0
  rw [(hdeg _ 0).1] at this
  omega

/-- The complete relation on two labels is a 2-to-2 constraint with one pair on each side. -/
example : dToDGames_wanted.isTwoToTwo 1 Set.univ := by
  rw [dToDGames_wanted.twoToTwo_spec]
  let pairs : Fin (2 * 1) ≃ Fin 1 × Fin 2 :=
    finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 2) (Fin 1))
  exact ⟨pairs, pairs, Equiv.refl _, fun a b => by simp [Subsingleton.elim (pairs a).1 (pairs b).1]⟩

/-- In a 2-to-2 constraint every left label is related to exactly two right labels: those of the
pair matched with its own pair. -/
example (m : ℕ) (Φ : Set (Fin (2 * m) × Fin (2 * m))) (hΦ : dToDGames_wanted.isTwoToTwo m Φ)
    (a : Fin (2 * m)) : Nat.card {b : Fin (2 * m) // (a, b) ∈ Φ} = 2 := by
  obtain ⟨leftPairs, rightPairs, matching, h⟩ := (dToDGames_wanted.twoToTwo_spec m Φ).1 hΦ
  let partners : {b : Fin (2 * m) // (a, b) ∈ Φ} ≃ Fin 2 :=
    { toFun := fun b => (rightPairs b.1).2
      invFun := fun j => ⟨rightPairs.symm (matching (leftPairs a).1, j), (h _ _).2 (by simp)⟩
      left_inv := fun b => Subtype.ext <| by
        simp only [(h a b.1).1 b.2, Prod.mk.eta, Equiv.symm_apply_apply]
      right_inv := fun j => by simp }
  rw [Nat.card_congr partners, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The empty relation on two labels is no 2-to-2 constraint. -/
example : ¬ dToDGames_wanted.isTwoToTwo 1 ∅ := by
  rw [dToDGames_wanted.twoToTwo_spec]
  rintro ⟨leftPairs, rightPairs, matching, h⟩
  exact (h 0 0).2 (Subsingleton.elim _ _)

end MetaMathlibExt.Complexity.KeyTheorems.DToDGames
