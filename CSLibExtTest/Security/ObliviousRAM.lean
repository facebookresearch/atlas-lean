/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.ObliviousRAM
import Mathlib.Tactic.NormNum

/-! # Tests for the abstract oblivious-RAM definitions -/

namespace Cslib.Security.ObliviousRAM

private abbrev ToyRun := RAMRun Bool Bool Nat Bool

-- Address projection keeps order and multiplicity, but neither values nor instructions.
example :
    (⟨[(false, true, 4), (true, false, 7), (true, true, 9)], true⟩ : ToyRun).accessPattern =
      [true, false, true] := rfl

private def publicLength (y : Bool) (_ : Unit) : ToyRun :=
  ⟨if y then [(false, true, 0)] else [], y⟩

-- Trace lengths may differ, and the length law is exactly the public condition.
example : IsObliviousRAM publicLength := by
  intro x y h
  have sim (b : Bool) : accessPatternLaw publicLength b =
      PMF.pure (if b then [true] else []) := by
    cases b <;> change (PMF.uniformFintype Unit).map (Function.const Unit _) = _ <;> simp
  rw [sim, sim]
  have len (b : Bool) : roundLaw publicLength b = PMF.pure (if b then 1 else 0) := by
    rw [roundLaw, sim, PMF.pure_map]
    cases b <;> rfl
  rw [len, len] at h
  have H : (if x then 1 else 0 : ℕ) = (if y then 1 else 0 : ℕ) := by
    by_contra hn
    have e := congrArg (fun p : PMF ℕ ↦ p (if x then 1 else 0)) h
    simp [PMF.pure_apply, hn] at e
  cases x <;> cases y <;> simp_all

private def disclosure (y : Bool) (_ : Unit) : ToyRun := ⟨[(false, y, 0)], false⟩

-- Equal access counts alone do not make a model oblivious.
example : ¬ IsObliviousRAM disclosure := by
  intro h
  have fixed (b : Bool) : accessPatternLaw disclosure b = PMF.pure [b] := by
    change (PMF.uniformFintype Unit).map (Function.const Unit [b]) = _
    simp
  have round (b : Bool) : roundLaw disclosure b = PMF.pure 1 := by
    rw [roundLaw, fixed, PMF.pure_map]
    rfl
  have e := h false true ((round false).trans (round true).symm)
  rw [fixed, fixed] at e
  have mass := congrArg (fun p : PMF (List Bool) ↦ p [false]) e
  simp [PMF.pure_apply] at mass

private def original (y : Bool) : ToyRun := ⟨[], y⟩
private def wrongOnOneOracle (y f : Bool) : ToyRun := ⟨[], if f then !y else y⟩

-- Exact output correctness is pointwise in the oracle, not an average guarantee.
example : ¬ IsObliviousSimulation original wrongOnOneOracle := by
  intro h
  have e := h.1 false true
  simp [original, wrongOnOneOracle] at e

private def oneRound (y : Bool) : ToyRun := ⟨[(false, false, 0)], y⟩
private def twoRounds (y _ : Bool) : ToyRun := ⟨[(false, true, 0), (false, true, 0)], y⟩

-- An abstract fixed-trace cost test with more than one possible oracle.
example : HasOverheadAtMost oneRound twoRounds (fun _ ↦ 2) :=
  hasOverheadAtMost_const_of_fixedTrace (fun t ↦ List.replicate (2 * t) true) 2
    (fun _ ↦ List.length_replicate) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable def successful (y : List (Request Unit Unit)) :
    PMF (List Bool × Option Nat) :=
  PMF.pure ([], some y.length)

-- The test concerns only an abstract constant observation with the specified answer.
-- It does not model a storage protocol or any particular efficiency assumption.
example (efficient : (ℕ → List Bool → PMF Bool) → Prop) :
    IsComputationallyOblivious successful List.length efficient := by
  refine ⟨?_, ⟨fun _ ↦ 0, ?_, ?_⟩⟩
  · intro y z _ _ test _ k
    use 1, Nat.zero_lt_one
    intro n _
    simp only [successful, PMF.pure_map, acceptanceProbability, sub_self, abs_zero]
    positivity
  · intro k
    use 1, Nat.zero_lt_one
    intro n _
    simp only [abs_zero]
    positivity
  · intro y
    simp only [successful, PMF.pure_map]
    simp

end Cslib.Security.ObliviousRAM
