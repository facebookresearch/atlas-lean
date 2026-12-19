/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Transducers.FunctionalityBridge
import CSLibExt.Computability.Automata.Transducers.FiniteTransducerCode
import Mathlib.Tactic.FinCases

/-! # Bounded functionality tests for normalized and untrimmed tables -/

namespace Cslib.Automata.LetterTransducer

private def branch (different : Bool) : Table (Fin 4) Unit Bool where
  start := 0
  final q := decide (q = 3)
  edge p _ q :=
    if p = 0 ∧ q = 1 then {[]}
    else if p = 0 ∧ q = 2 then {if different then [false] else [true]}
    else if p = 1 ∧ q = 3 then {[true]}
    else if p = 2 ∧ q = 3 then {[]}
    else ∅

-- Two successful paths do not make a relation nonfunctional when their
-- outputs agree. In the other table the conflict is first seen at length two.
example : (branch false).outputs 0 3 [(), ()] = {[true]} := by decide +kernel
example : (branch true).outputs 0 3 [(), ()] = {[true], [false]} := by decide +kernel
example : (branch false).checkEntries = true := by decide +kernel
private theorem conflicting_check : (branch true).checkEntries = false := by decide +kernel

private theorem branch_normalized (b : Bool) : (branch b).Normalized := by
  refine ⟨?_, ⟨3, by change (3 : Fin 4) ≠ 0; decide, rfl, ?_, ?_, ?_⟩⟩
  · intro q
    cases b <;> fin_cases q
    · exact ⟨⟨[], [], ((branch false).mem_outputs_iff ..).1 (by decide)⟩,
        ⟨3, [(), ()], [true], rfl, ((branch false).mem_outputs_iff ..).1 (by decide)⟩⟩
    · exact ⟨⟨[()], [], ((branch false).mem_outputs_iff ..).1 (by decide)⟩,
        ⟨3, [()], [true], rfl, ((branch false).mem_outputs_iff ..).1 (by decide)⟩⟩
    · exact ⟨⟨[()], [true], ((branch false).mem_outputs_iff ..).1 (by decide)⟩,
        ⟨3, [()], [], rfl, ((branch false).mem_outputs_iff ..).1 (by decide)⟩⟩
    · exact ⟨⟨[(), ()], [true], ((branch false).mem_outputs_iff ..).1 (by decide)⟩,
        ⟨3, [], [], rfl, ((branch false).mem_outputs_iff ..).1 (by decide)⟩⟩
    · exact ⟨⟨[], [], ((branch true).mem_outputs_iff ..).1 (by decide)⟩,
        ⟨3, [(), ()], [true], rfl, ((branch true).mem_outputs_iff ..).1 (by decide)⟩⟩
    · exact ⟨⟨[()], [], ((branch true).mem_outputs_iff ..).1 (by decide)⟩,
        ⟨3, [()], [true], rfl, ((branch true).mem_outputs_iff ..).1 (by decide)⟩⟩
    · exact ⟨⟨[()], [false], ((branch true).mem_outputs_iff ..).1 (by decide)⟩,
        ⟨3, [()], [], rfl, ((branch true).mem_outputs_iff ..).1 (by decide)⟩⟩
    · exact ⟨⟨[(), ()], [true], ((branch true).mem_outputs_iff ..).1 (by decide)⟩,
        ⟨3, [], [], rfl, ((branch true).mem_outputs_iff ..).1 (by decide)⟩⟩
  · intro q h
    exact Or.inl (of_decide_eq_true h)
  · intro p a
    fin_cases p <;> cases a <;> cases b <;> decide
  · intro a q
    fin_cases q <;> cases a <;> cases b <;> decide

example : ∀ w, ((branch false).toWordTransducer.realized w).Subsingleton :=
  (Table.checkEntries_iff_realized (branch_normalized false)).1 (by decide +kernel)

example : ¬(branch true).Functional := by
  intro h
  have h' := (Table.checkEntries_iff_functional (branch_normalized true)).2 h
  rw [conflicting_check] at h'
  cases h'

-- An entry conflict on an inaccessible component does not make the
-- accepted transduction nonfunctional. This is why the trim condition matters.
private def deadBranch : Table (Fin 2) Unit Bool where
  start := 0
  final q := decide (q = 0)
  edge p _ q := if p = 1 ∧ q = 1 then {[false], [true]} else ∅

example : deadBranch.checkEntries = false ∧ deadBranch.Functional := by
  refine ⟨by decide +kernel, ?_⟩
  intro w x y p q _ _ hx hy
  cases w with
  | nil =>
    exact ((deadBranch.produces_nil ..).1 hx).2.trans ((deadBranch.produces_nil ..).1 hy).2.symm
  | cons a w =>
    obtain ⟨r, u, v, hu, _, _⟩ := (deadBranch.produces_cons ..).1 hx
    have hzero : deadBranch.edge deadBranch.start a r = ∅ := by simp [deadBranch]
    rw [hzero] at hu
    exact (Finset.notMem_empty _ hu).elim

-- The general packet grammar allows whole words, epsilon input, and
-- output symbols independently of the input alphabet.
example : (WordTransducer.decode (1, 0, 1, 0, [0], [(0, [], [0], 0)])).isSome = true := by
  decide +kernel

example : (WordTransducer.decode (1, 0, 1, 0, [0], [(0, [0], [], 0)])).isNone = true := by
  decide +kernel

end Cslib.Automata.LetterTransducer
