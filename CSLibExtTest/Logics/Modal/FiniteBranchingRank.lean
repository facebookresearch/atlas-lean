/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.FiniteBranchingRank

open Cslib.Modal

private def countdownModel : KripkeModel Nat Unit where
  nonempty_world := ⟨0⟩
  rel x y := x = y + 1
  valuation _ _ := False

private theorem countdownFinite (x : Nat) : Finite {y // countdownModel.rel x y} :=
  Finite.of_injective (fun _ => ()) (by
    intro a b _
    apply Subtype.ext
    have ha : x = a.1 + 1 := a.2
    have hb : x = b.1 + 1 := b.2
    omega)

private noncomputable abbrev countdownSuccessors (x : Nat) : Fintype {y // countdownModel.rel x y} :=
  @Fintype.ofFinite _ (countdownFinite x)

private theorem countdownDecreases {x y : Nat} (edge : countdownModel.rel x y) : y < x := by
  change x = y + 1 at edge
  omega

private theorem countdownTerminates : WellFounded (fun y x => countdownModel.rel x y) :=
  countdownModel.wellFounded_of_decreasing_natRank id (fun _ _ h => countdownDecreases h)

-- There are infinitely many worlds and no uniform bound, but each rank is finite.
example (n : Nat) : countdownModel.finiteBranchRank countdownTerminates countdownSuccessors n =
    n := by
  apply le_antisymm
  · exact countdownModel.finiteBranchRank_le countdownTerminates countdownSuccessors id
      (fun _ _ e => countdownDecreases e) n
  · induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.le_trans (Nat.succ_le_succ ih)
        (countdownModel.finiteBranchRank_decreases countdownTerminates countdownSuccessors
          (x := n + 1) (y := n) rfl)

-- A new root leading to every countdown state keeps well-foundedness but destroys any Nat rank.
private def fanModel : KripkeModel (Option Nat) Unit where
  nonempty_world := ⟨none⟩
  rel x y := match x, y with
    | none, some _ => True
    | some k, some j => k = j + 1
    | _, _ => False
  valuation _ _ := False

private theorem fanLeafAcc (n : Nat) : Acc (fun y x => fanModel.rel x y) (some n) := by
  induction n with
  | zero =>
    refine Acc.intro _ ?_
    intro y edge
    cases y with
    | none => exact False.elim edge
    | some j =>
      change 0 = j + 1 at edge
      omega
  | succ n ih =>
    refine Acc.intro _ ?_
    intro y edge
    cases y with
    | none => exact False.elim edge
    | some j =>
      change n + 1 = j + 1 at edge
      have eq : j = n := by omega
      subst j
      exact ih

example : WellFounded (fun y x => fanModel.rel x y) := by
  constructor
  intro x
  cases x with
  | some n => exact fanLeafAcc n
  | none =>
    refine Acc.intro _ ?_
    intro y edge
    cases y with
    | none => exact False.elim edge
    | some n => exact fanLeafAcc n

example : ¬ ∃ rank : Option Nat → Nat, ∀ ⦃x y⦄, fanModel.rel x y → rank y < rank x := by
  rintro ⟨rank, decreases⟩
  have below (n : Nat) : n ≤ rank (some n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.le_trans (Nat.succ_le_succ ih)
        (decreases (x := some (n + 1)) (y := some n) rfl)
  exact (Nat.not_lt_of_ge (below (rank none)))
    (decreases (x := none) (y := some (rank none)) trivial)
