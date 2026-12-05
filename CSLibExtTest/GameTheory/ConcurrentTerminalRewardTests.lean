/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.GameTheory.ConcurrentTerminalReward
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for concurrent terminal-reward games

A two-state arena with one player and one action: from the start `false` the only joint action
leads to the sink `true`, which is final and pays `5`. The matching prefix of length one has
mass one, a prefix with the wrong initial state or one that does not move to the sink has mass
zero, the run that reaches the sink receives its reward, and a run that never reaches a final
state pays zero.
-/

namespace CSLibExtTest.GameTheory.ConcurrentTerminalReward

open Cslib.GameTheory.ConcurrentTerminalReward

/-- Two states: from the start `false` the only joint action leads to the sink `true`, which is
final. -/
noncomputable def toSink : Arena Bool Unit Unit :=
  deterministicArena (fun _ _ => Set.univ) (fun _ _ => Set.univ_nonempty) (fun _ _ => true)

theorem isFinal_true : toSink.IsFinal true := fun _ => rfl

theorem not_isFinal_false : ¬ toSink.IsFinal false := by
  intro h
  have := congrArg (fun p : PMF Bool => p true) (h fun _ => ())
  simp [toSink, deterministicArena, PMF.pure_apply] at this

/-- The sink pays `5`. -/
noncomputable def sinkGame : TerminalRewardGame Bool Unit Unit := ⟨toSink, fun _ _ => 5⟩

example : sinkGame.HasRationalRewards := fun _ _ => ⟨5, by rw [Rat.cast_ofNat]; rfl⟩

/-- The only strategy: play the only action. -/
noncomputable def σ : ∀ i, Strategy toSink i := fun _ =>
  ⟨fun _ => PMF.pure (), fun _ _ _ => Set.mem_univ _⟩

theorem nextProbability_eq (h : StateHistory Bool) (t : Bool) :
    nextProbability toSink σ h t = if t = true then 1 else 0 := by
  simp [nextProbability, σ, toSink, deterministicArena, PMF.pure_apply]

/-- The run that starts at `false` and then stays at the sink. -/
def hit (n : ℕ) : Bool := if n = 0 then false else true

/-- The matching prefix of length one has mass one. -/
example : prefixProbability toSink σ false hit 1 = 1 := by
  simp [prefixProbability, hit, nextProbability_eq]

/-- A prefix that does not start at the initial state has mass zero. -/
example : prefixProbability toSink σ true hit 1 = 0 := by
  simp [prefixProbability, hit]

/-- A prefix that does not move to the sink has mass zero. -/
example : prefixProbability toSink σ false (fun _ => false) 1 = 0 := by
  simp [prefixProbability, nextProbability_eq]

/-- The empty prefix (time `0`) has mass one exactly at the initial state. -/
example : prefixProbability toSink σ false hit 0 = 1 := by
  simp [prefixProbability, hit]

example : toSink.IsRun hit := fun n =>
  ⟨fun _ => (), by simp [toSink, deterministicArena, hit]⟩

/-- The run that reaches the sink receives its reward. -/
example : sinkGame.runReward () hit = 5 := by
  have h : sinkGame.arena.Terminates hit := ⟨1, isFinal_true⟩
  simp only [TerminalRewardGame.runReward, h, ↓reduceDIte]
  rfl

/-- A run that stays at the start never terminates and pays zero. -/
example : sinkGame.runReward () (fun _ => false) = 0 := by
  have h : ¬ sinkGame.arena.Terminates (fun _ => false) := by
    rintro ⟨n, hn⟩
    exact not_isFinal_false hn
  simp [TerminalRewardGame.runReward, h]

end CSLibExtTest.GameTheory.ConcurrentTerminalReward
