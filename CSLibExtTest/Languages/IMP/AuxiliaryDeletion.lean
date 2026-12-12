/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.AuxiliaryDeletion
import Mathlib.Data.Set.Insert

/-! Tests for deletion-caused emptiness, two-pass deletion, and the semantic side condition. -/

namespace Cslib.IMP.OwickiGries.DeletionTests

open Program
open Cslib.AuxiliaryVariablesOfParallelProgramWanted

local instance : DecidablePred (· ∈ ({0} : Set Nat)) :=
  fun x => inferInstanceAs (Decidable (x = 0))

private abbrev ghost (a : Bool) : Program a := .assign 0 (.const 1)
private abbrev visible (a : Bool) : Program a := .assign 1 (.const 7)

-- Removing an assignment beside an original skip must not remove that original skip
-- from a surrounding sequence. Erasure in place would instead leave two skips there.
example : let p : Program false := .seq (.seq (ghost false) .skip) (visible false)
    p.deleteVars {0} = .seq .skip (visible false) ∧
    p.erase {0} = .seq (.seq .skip .skip) (visible false) := by constructor <;> rfl

-- A parallel component remains even when emptied; the await body drops just the ghost.
example : let p : Program false := .par (ghost false) (.await (.truth true)
      (.seq (ghost true) (visible true)))
    p.deleteVars {0} = .par .skip (.await (.truth true) (visible true)) := by rfl

-- The original wanted's equations distinguish deleting both sides from retaining two skips.
example : auxiliaryDeletion.val {0} (Program.seq (ghost false) (ghost false)) = .skip ∧
    auxiliaryDeletion.val {0} (Program.seq (.skip : Program false) .skip) = .seq .skip .skip := by
  obtain ⟨_, _, seqRule, _⟩ := auxiliaryDeletion.property.1
  exact ⟨(seqRule _ _ _).1 (by simp [EmptiedBy]) (by simp [EmptiedBy]),
    (seqRule _ _ _).2.2.2 (by simp [EmptiedBy]) (by simp [EmptiedBy])⟩

open Classical in
example {a} (p : Program a) : (p.deleteVars {0, 1}).deleteVars {1, 2} =
    p.deleteVars (({0, 1} : Set Nat) ∪ {1, 2}) := deleteVars_union _ _ p

-- Dropping the auxiliary criterion is unsound for the original program: assigning 1 to
-- variable 0 and copying it into visible variable 1 produces 1, not the initial 0.
private abbrev bad : Program true := .seq (ghost true) (.assign 1 (.var 0))
private abbrev zeros : State := fun _ => 0

example : ¬ bad.Auxiliary {0} ∧
    (∃ t, BigStep bad.toCmd zeros t ∧ t 1 = 1) ∧
    (∀ t, BigStep (bad.deleteVars {0}).toCmd zeros t → t 1 = 0) := by
  constructor
  · intro ok
    have rhs := ok.2.resolve_left (by decide)
    exact rhs 0 (by decide) .var
  constructor
  · simp only [bad, ghost, Program.toCmd_seq, Program.toCmd_assign]
    exact ⟨_, .seq (.assign _ _ _) (.assign _ _ _), by simp [AExp.eval]⟩
  · intro t step
    change BigStep (Program.assign 1 (.var 0) : Program true).toCmd zeros t at step
    rw [Program.toCmd_assign] at step
    rw [BigStep.assign_iff] at step
    simp [step, AExp.eval]

-- A false guard remains blocked on both sides, even with different ghost values.
example : let g : BExp := .truth false
    let p : Program true := .seq (ghost true) (visible true)
    let t : State := fun x => if x = 0 then 9 else 0
    ¬ (g.eval zeros = true ∧ ∃ u, BigStep p.toCmd zeros u) ∧
      ¬ (g.eval t = true ∧ ∃ v, BigStep (p.deleteVars {0}).toCmd t v) := by
  dsimp [BExp.eval]; simp

end Cslib.IMP.OwickiGries.DeletionTests
