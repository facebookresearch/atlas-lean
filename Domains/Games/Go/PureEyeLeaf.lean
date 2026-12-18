/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.PureEyeStrategy

@[expose] public section

/-! A checked pure-eye leaf interface. Raw finite witnesses carry no geometry
proofs. Acceptance constructs a full Sanko strategy using the symbolic theorem. -/
namespace Go.PureEyeLeaf
open PureEyeFamily
variable {rows cols : Nat}

structure Witness (rows cols : Nat) where
  cores : List (Core rows cols)
  rooms : List (Finset (Point rows cols))
  deriving DecidableEq

def Witness.Valid (w : Witness rows cols) : Prop :=
  (∀ a ∈ w.rooms.toFinset, ∀ b ∈ w.rooms.toFinset, a ≠ b → Disjoint a b) ∧
  (∀ room ∈ w.rooms.toFinset, ∀ p ∈ room, ∀ q,
    Adjacent p q → q ∉ room → q ∈ w.cores.toFinset.biUnion Core.stones) ∧
  (∀ room ∈ w.rooms.toFinset, ∀ p ∈ room, ∃ core ∈ w.cores.toFinset, ∃ q ∈ core.stones, Adjacent p q) ∧
  (∀ core ∈ w.cores.toFinset, ∃ a ∈ w.rooms.toFinset, ∃ b ∈ w.rooms.toFinset, a ≠ b ∧
    (∀ p ∈ a, ∃ q ∈ core.stones, Adjacent p q) ∧
    (∀ p ∈ b, ∃ q ∈ core.stones, Adjacent p q))

/-- Enumerate a supplied finite set in the board's canonical point order. -/
def members (points : Finset (Point rows cols)) : List (Point rows cols) :=
  (Playout.points rows cols).filter (fun p => decide (p ∈ points))

private theorem mem_members (points : Finset (Point rows cols)) (p : Point rows cols) :
    p ∈ members points ↔ p ∈ points := by simp [members]

/-- Every room point must touch a supplied core stone. -/
def vitalTo (core : Core rows cols) (room : Finset (Point rows cols)) : Bool :=
  (members room).all (fun p => (members core.stones).any (fun q => decide (Adjacent p q)))

/-- Bounded scans of the supplied cores/rooms and actual board points. -/
def Witness.validate (w : Witness rows cols) : Bool :=
  w.rooms.all (fun a => w.rooms.all (fun b => decide (a ≠ b → Disjoint a b))) &&
  w.rooms.all (fun room => (members room).all (fun p =>
    (Playout.points rows cols).all (fun q =>
      decide (Adjacent p q → q ∉ room → q ∈ w.cores.toFinset.biUnion Core.stones)))) &&
  w.rooms.all (fun room => (members room).all (fun p =>
    w.cores.any (fun core => (members core.stones).any (fun q => decide (Adjacent p q))))) &&
  w.cores.all (fun core => w.rooms.any (fun a => w.rooms.any (fun b =>
    decide (a ≠ b) && (vitalTo core a && vitalTo core b))))

theorem Witness.validate_correct (w : Witness rows cols) : w.validate = true ↔ w.Valid := by
  simp only [Witness.validate, Witness.Valid, vitalTo, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, List.mem_toFinset, mem_members, Playout.mem_points,
    forall_true_left, and_assoc]

instance (w : Witness rows cols) : Decidable w.Valid :=
  if checked : w.validate = true then .isTrue ((w.validate_correct).mp checked)
  else .isFalse (fun valid => checked ((w.validate_correct).mpr valid))

def Witness.geometry (w : Witness rows cols) (valid : w.Valid) : Geometry rows cols where
  cores := w.cores.toFinset
  rooms := w.rooms.toFinset
  separate := valid.1
  boundary := valid.2.1
  vital := valid.2.2.1
  eyes := valid.2.2.2

instance (g : Geometry rows cols) (owner : Color) (komi2 : Int) :
    Decidable (AreaSufficient g owner komi2) := by
  cases owner <;> unfold AreaSufficient <;> infer_instance

def Conditions (g : Geometry rows cols) (owner : Color) (komi2 : Int) (s : State rows cols) : Prop :=
  s.phase = .playing ∧ s.consecutivePasses ≤ 1 ∧ s.staticContinuesFor owner ∧
  AreaSufficient g owner komi2 ∧ Holds g owner s.board ∧ s.board.HasLiberties ∧
  s.territoryProtected owner g.territory

instance (g : Geometry rows cols) (owner : Color) (komi2 : Int) (s : State rows cols) :
    Decidable (Conditions g owner komi2 s) := by
  unfold Conditions
  infer_instance

def check (w : Witness rows cols) (owner : Color) (komi2 : Int) (s : State rows cols) : Bool :=
  if valid : w.Valid then decide (Conditions (w.geometry valid) owner komi2 s) else false

/-- True is a full winning strategy, not a terminal-board label. Every legal
opponent move, actual capture, PSK exclusion, resignation and pass is covered. -/
theorem check_sound (w : Witness rows cols) (owner : Color) (komi2 : Int) (s : State rows cols)
    (checked : check w owner komi2 s = true) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate owner
      (Outcome.ThresholdWin owner komi2) s s.terminationRank) := by
  unfold check at checked
  split at checked
  · have conditions := of_decide_eq_true checked
    obtain ⟨playing, passes, continues, enough, holds, valid, protection⟩ := conditions
    exact PureEyeFamily.certificate enough s playing holds valid protection passes continues
  · cases checked

end Go.PureEyeLeaf
