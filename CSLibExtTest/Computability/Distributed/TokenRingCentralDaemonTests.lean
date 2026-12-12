/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.TokenRingCentralDaemon
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

/-!
# Tests for Dijkstra's token ring under a central daemon

* Two machines with counters in `ZMod 2`: the configurations `(0, 0)`, `(1, 0)`, `(1, 1)` and
  `(0, 1)`, repeated, form an infinite execution of the central daemon starting in a legitimate
  configuration, so the rotation statement applies to an actual execution; after three steps only
  machine `1` is privileged.
* Three machines with counters in `ZMod 3`: every execution whose legitimate initial configuration
  has machine `0` privileged has only machine `2` privileged after five steps.
* `K = 1` on two machines: the move of machine `0` from the constant configuration leaves machine
  `0` the only privileged machine, so the privilege does not rotate without `K ≥ 2`.
-/

@[expose] public section

namespace Cslib.Distributed.TokenRing.CentralDaemonTests

/-- The configurations `(0, 0)`, `(1, 0)`, `(1, 1)` and `(0, 1)` of two machines with counters in
`ZMod 2`, by index modulo `4`. -/
def cfg : ℕ → ZMod (1 + 1) → ZMod 2
  | 0 => ![0, 0]
  | 1 => ![1, 0]
  | 2 => ![1, 1]
  | _ => ![0, 1]

/-- The configurations of `cfg`, repeated with period `4`. -/
def run (t : ℕ) : ZMod (1 + 1) → ZMod 2 := cfg (t % 4)

-- Each configuration of `run` is followed by a step of the central daemon: machines `0`, `1`,
-- `0` and `1` move in turn.
theorem run_isExecution :
    (central_daemon_lts 1 2).OmegaExecution run (Cslib.ωSequence.const ()) := by
  intro t
  show Step (run t) (run (t + 1))
  have ht : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
  unfold run
  rw [ht]
  have h4 : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases t % 4
  · exact ⟨0, by unfold privileged cfg; decide, by unfold moveVal cfg; decide⟩
  · exact ⟨1, by unfold privileged cfg; decide, by unfold moveVal cfg; decide⟩
  · exact ⟨0, by unfold privileged cfg; decide, by unfold moveVal cfg; decide⟩
  · exact ⟨1, by unfold privileged cfg; decide, by unfold moveVal cfg; decide⟩

-- The initial configuration `(0, 0)` is legitimate: only machine `0` is privileged.
theorem run_zero_legit : Legit (run 0) :=
  ⟨0, by unfold privileged run cfg; decide, fun j hj => by
    revert hj
    unfold privileged run cfg
    revert j
    decide⟩

-- So the rotation statement applies to `run`: after three steps only machine `1` is privileged.
example : ∀ j, privileged (run 3) j ↔ j = 1 := by
  obtain ⟨i, hi⟩ :=
    (exists_step_and_token_circulation 1 2 le_rfl le_rfl).2 run run_isExecution run_zero_legit
  have hi0 : i = 0 := by
    have h := (hi 0 0).1 (by unfold privileged run cfg; decide)
    simpa using h.symm
  intro j
  rw [hi 3 j, hi0]
  constructor <;> intro h <;> rw [h] <;> decide

-- Every configuration of three machines with counters in `ZMod 3` has a step.
example (x : ZMod (2 + 1) → ZMod 3) : ∃ y, Step x y :=
  (exists_step_and_token_circulation 2 3 (by norm_num) (by norm_num)).1 x

-- On three machines with counters in `ZMod 3`, if the legitimate initial configuration of an
-- execution has machine `0` privileged, then after five steps only machine `0 + 5 = 2` is.
example (ss : ℕ → ZMod (2 + 1) → ZMod 3)
    (hss : (central_daemon_lts 2 3).OmegaExecution ss (Cslib.ωSequence.const ()))
    (h0 : Legit (ss 0)) (hp : privileged (ss 0) 0) (j : ZMod (2 + 1)) :
    privileged (ss 5) j ↔ j = 2 := by
  obtain ⟨i, hi⟩ :=
    (exists_step_and_token_circulation 2 3 (by norm_num) (by norm_num)).2 ss hss h0
  have hi0 : i = 0 := by
    have h := (hi 0 0).1 hp
    simpa using h.symm
  rw [hi 5 j, hi0]
  constructor <;> intro h <;> rw [h] <;> decide

-- With `K = 1` the privilege stays at machine `0`: from the constant configuration of two
-- machines, the move of machine `0` leaves machine `0` privileged and machine `1` unprivileged.
example :
    privileged (Function.update (fun _ : ZMod (1 + 1) => (0 : ZMod 1)) 0
        (moveVal (fun _ : ZMod (1 + 1) => (0 : ZMod 1)) 0)) 0 ∧
      ¬ privileged (Function.update (fun _ : ZMod (1 + 1) => (0 : ZMod 1)) 0
        (moveVal (fun _ : ZMod (1 + 1) => (0 : ZMod 1)) 0)) 1 := by
  unfold privileged moveVal
  decide

end Cslib.Distributed.TokenRing.CentralDaemonTests
