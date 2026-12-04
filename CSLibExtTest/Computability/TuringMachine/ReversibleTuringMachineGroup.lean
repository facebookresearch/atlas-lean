/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.TuringMachine.ReversibleTuringMachineGroup
import Mathlib.Algebra.Group.Int.Defs

/-! # Tests for moving-head rules and subgroups of reversible machines -/

open Cslib.ReversibleTuringMachine

private abbrev Config := Configuration Bool Unit ℤ

private def origin : Config := ⟨fun _ ↦ false, (), 0⟩

-- The rule writes one site to the right of the old head, then moves by two.
private def writeAndJump : LocalRule Bool Unit (∅ : Finset ℤ) {1} :=
  fun _ ↦ (fun _ ↦ true, (), 2)

example : (writeAndJump.step origin).head = 2 ∧
    (writeAndJump.step origin).tape 1 = true ∧ (writeAndJump.step origin).tape 3 = false := by
  simp [LocalRule.step, writeAndJump, origin]

-- From the new head, the next rule can see the just-written site at relative position -1.
private def readLeft : LocalRule Bool Unit ({-1} : Finset ℤ) {0} :=
  fun x ↦ (fun _ ↦ x.1 ⟨-1, by simp⟩, x.2, 0)

example : IsLocal (readLeft.step ∘ writeAndJump.step) :=
  IsLocal.comp ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩

example : (readLeft.step (writeAndJump.step origin)).tape 2 = true := by
  simp [LocalRule.step, Configuration.read, writeAndJump, readLeft, origin]

private def shiftHead (d : ℤ) (c : Config) : Config := { c with head := c.head + d }

-- A classical shift copies the symbol at the head back to the same site.
example : IsClassical (shiftHead 1) := by
  let rule : LocalRule Bool Unit ({0} : Finset ℤ) {0} := fun x ↦ (x.1, x.2, 1)
  refine ⟨rule, ?_, ?_⟩
  · funext c
    apply Configuration.ext
    · funext j
      have hback : c.head + (j - c.head) = j := by omega
      simp only [shiftHead, LocalRule.step, rule, Configuration.read]
      split
      · exact congrArg c.tape hback.symm
      · rfl
    · rfl
    · rfl
  · intro _
    change (-1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ 1
    decide

-- Inspecting the head at the origin rules out shifts beyond either endpoint.
private theorem classical_shift_bounds {d : ℤ} (h : IsClassical (shiftHead d)) :
    -1 ≤ d ∧ d ≤ 1 := by
  obtain ⟨rule, hr, hb⟩ := h
  have he : d = (rule (origin.read ({0} : Finset ℤ), origin.state)).2.2 := by
    simpa [shiftHead, LocalRule.step, origin] using
      congrArg Configuration.head (congrFun hr origin)
  rw [he]
  exact hb _

example : ¬IsClassical (shiftHead 2) := fun h ↦ (by decide : ¬(2 : ℤ) ≤ 1) (classical_shift_bounds h).2

example : ¬IsClassical (shiftHead (-2)) := fun h ↦
  (by decide : ¬(-1 : ℤ) ≤ -2) (classical_shift_bounds h).1

private def shiftEquiv (d : ℤ) : Equiv.Perm Config where
  toFun := shiftHead d
  invFun := shiftHead (-d)
  left_inv c := by apply Configuration.ext <;> simp [shiftHead, add_assoc]
  right_inv c := by apply Configuration.ext <;> simp [shiftHead, add_assoc]

private theorem isLocal_shift (d : ℤ) : IsLocal (shiftHead d) := by
  refine ⟨∅, ∅, fun x ↦ (fun i ↦ False.elim (Finset.notMem_empty _ i.2), x.2, d), ?_⟩
  funext c
  apply Configuration.ext <;> simp [LocalRule.step, shiftHead]

private def moveOne : reversibleMachines (σ := Bool) (Q := Unit) (Γ := ℤ) :=
  ⟨shiftEquiv 1, isLocal_shift 1, isLocal_shift (-1)⟩

-- Head translation is a reversible tape-preserving machine, but not a local permutation.
private theorem moveOne_mem : moveOne ∈ finiteStateMachines := fun _ ↦ rfl

example : moveOne ∈ elementaryMachines := by
  change moveOne ∈ localPermutations ⊔ finiteStateMachines
  exact (show finiteStateMachines (σ := Bool) (Q := Unit) (Γ := ℤ) ≤
    localPermutations ⊔ finiteStateMachines from le_sup_right) moveOne_mem

example : moveOne ∉ localPermutations := by
  intro h
  have e : (1 : ℤ) = 0 := h origin
  exact one_ne_zero e
