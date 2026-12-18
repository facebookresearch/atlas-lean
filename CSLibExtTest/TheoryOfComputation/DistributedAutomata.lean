/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.DistributedAutomata

/-!
# Tests for distributed automata

Runs, acceptance, languages, directed paths, the two presentations and quasi-acyclicity on small
graphs and automata over the alphabet `Bool`, through the laws of `distributedAutomata`.
-/

namespace CSLibExtTest.TheoryOfComputation.DistributedAutomata

open Cslib.DistributedAutomataWanted

local notation "𝒟" => distributedAutomata Bool

/-- The path `0 → 1`, with vertex `0` labeled `true` and vertex `1` labeled `false`. -/
def pathTwo : Graph Bool 1 where
  nodeCount := 1
  edge _ v w := v = 0 ∧ w = 1
  label v := decide (v = 0)

/-- The same path numbered the other way: `1 → 0`, with vertex `1` labeled `true`. -/
def pathTwoReversed : Graph Bool 1 where
  nodeCount := 1
  edge _ v w := v = 1 ∧ w = 0
  label v := decide (v = 1)

/-- One vertex labeled `false`, without edges. -/
def isolatedVertex : Graph Bool 1 where
  nodeCount := 0
  edge _ _ _ := False
  label _ := false

open Classical in
/-- Flooding: a vertex switches to state `1`, and stays there, once it is labeled `true` or sees a
predecessor in state `1`; state `1` accepts. -/
noncomputable def flood : Automaton Bool 1 where
  stateCount := 1
  machine :=
    { step := fun q x => if q = 1 ∨ x.1 = true ∨ (1 : Fin 2) ∈ x.2 0 then 1 else 0
      start := 0
      accept := {1} }

open Classical in
/-- Flooding in the initialized presentation: vertices labeled `true` start in state `1`. -/
noncomputable def floodInit : InitializedAutomaton Bool where
  stateCount := 1
  initial a := if a then 1 else 0
  transition q S := if q = 1 ∨ (1 : Fin 2) ∈ S then 1 else 0
  accepting := {1}

/-- A toggle between states `0` and `1`, ignoring its predecessors. -/
def toggle : InitializedAutomaton Bool where
  stateCount := 1
  initial _ := 0
  transition q _ := if q = 0 then 1 else 0
  accepting := {1}

open Classical in
theorem flood_step (q : Fin (flood.stateCount + 1)) (a : Bool)
    (S : Fin 1 → Set (Fin (flood.stateCount + 1))) :
    flood.machine.step q (a, S) = if q = 1 ∨ a = true ∨ 1 ∈ S 0 then 1 else 0 :=
  rfl

theorem flood_start : flood.machine.start = 0 := rfl

open Classical in
theorem floodInit_transition (q : Fin (floodInit.stateCount + 1))
    (S : Set (Fin (floodInit.stateCount + 1))) :
    floodInit.transition q S = if q = 1 ∨ 1 ∈ S then 1 else 0 :=
  rfl

theorem floodInit_initial (a : Bool) : floodInit.initial a = if a then 1 else 0 := rfl

/-! ### Runs and acceptance -/

-- The `true`-labeled vertex switches on after one round.
theorem flood_pathTwo_one_zero : (𝒟).run flood pathTwo 1 0 = 1 := by
  rw [DistributedAutomataData.run_succ, flood_step]
  exact ite_eq_left (Or.inr (Or.inl rfl))

-- Its successor is still off after one round: at time `0` its predecessor was off.
theorem flood_pathTwo_one_one : (𝒟).run flood pathTwo 1 1 = 0 := by
  rw [DistributedAutomataData.run_succ, flood_step]
  refine ite_eq_right ?_
  rintro (h | h | ⟨w, -, h⟩)
  · rw [DistributedAutomataData.run_zero, flood_start] at h
    exact absurd h (by decide)
  · exact absurd h (by decide)
  · rw [DistributedAutomataData.run_zero, flood_start] at h
    exact absurd h (by decide)

-- It switches on in the second round, once it sees its predecessor on.
theorem flood_pathTwo_two_one : (𝒟).run flood pathTwo 2 1 = 1 := by
  rw [DistributedAutomataData.run_succ]
  have hseen : (1 : Fin 2) ∈ {q | ∃ w, pathTwo.edge 0 w 1 ∧ (𝒟).run flood pathTwo 1 w = q} :=
    ⟨0, ⟨rfl, rfl⟩, flood_pathTwo_one_zero⟩
  rw [flood_step]
  exact ite_eq_left (Or.inr (Or.inr hseen))

theorem flood_accepts_pathTwo : (𝒟).accepts flood ⟨pathTwo, 1⟩ :=
  ((𝒟).accepts_spec flood _).2 ⟨2, flood_pathTwo_two_one⟩

-- On an isolated `false`-labeled vertex, flooding never switches on, so it rejects.
theorem flood_isolatedVertex_run (t : ℕ) (v : Fin (isolatedVertex.nodeCount + 1)) :
    (𝒟).run flood isolatedVertex t v = 0 := by
  induction t generalizing v with
  | zero => exact (𝒟).run_zero flood isolatedVertex v
  | succ t ih =>
    rw [DistributedAutomataData.run_succ, ih, flood_step]
    refine ite_eq_right ?_
    rintro (h | h | ⟨w, h, -⟩)
    · exact absurd h (by decide)
    · exact Bool.false_ne_true h
    · exact h

example : ¬ (𝒟).accepts flood ⟨isolatedVertex, 0⟩ := by
  rw [DistributedAutomataData.accepts_spec]
  rintro ⟨t, ht⟩
  have h1 : (𝒟).run flood isolatedVertex t 0 = 1 := ht
  rw [flood_isolatedVertex_run] at h1
  exact absurd h1 (by decide)

/-! ### Languages identify isomorphic pointed graphs -/

theorem pathTwo_isomorphic_reversed :
    Isomorphic (⟨pathTwo, 1⟩ : PointedGraphData Bool 1) ⟨pathTwoReversed, 0⟩ :=
  ⟨Equiv.swap 0 1, by decide, by decide, by simp only [pathTwo, pathTwoReversed]; decide⟩

example : Quot.mk Isomorphic ⟨pathTwo, 1⟩ ∈ (𝒟).language flood :=
  ((𝒟).language_spec flood _).2 flood_accepts_pathTwo

-- Acceptance transfers to the other numbering through the language on isomorphism classes.
example : (𝒟).accepts flood ⟨pathTwoReversed, 0⟩ := by
  rw [← DistributedAutomataData.language_spec, ← Quot.sound pathTwo_isomorphic_reversed,
    DistributedAutomataData.language_spec]
  exact flood_accepts_pathTwo

example : ¬ (𝒟).empty flood := by
  rw [DistributedAutomataData.empty_spec, not_not]
  exact ⟨_, ((𝒟).language_spec flood _).2 flood_accepts_pathTwo⟩

/-! ### Directed paths -/

theorem pathTwo_directedPath : (𝒟).directedPath ⟨pathTwo, 1⟩ :=
  ((𝒟).directedPath_spec _).2 ⟨Equiv.refl _, rfl, by simp only [pathTwo]; decide⟩

-- Pointed at its first vertex, the path is no directed path: the point must come last.
example : ¬ (𝒟).directedPath ⟨pathTwo, 0⟩ := by
  rw [DistributedAutomataData.directedPath_spec]
  rintro ⟨e, hlast, hedge⟩
  have hstep : (e 0).val + 1 = (e 1).val := (hedge 0 1).1 ⟨rfl, rfl⟩
  have hlast' : (e 0).val = 1 := hlast
  have hbound := (e 1).isLt
  change (e 1).val < 2 at hbound
  omega

example : ¬ (𝒟).directedPathEmpty flood := by
  rw [DistributedAutomataData.directedPathEmpty_spec, not_not]
  exact ⟨⟨pathTwo, 1⟩, pathTwo_directedPath, flood_accepts_pathTwo⟩

/-! ### The two presentations -/

example : (𝒟).initializedAccepts ((𝒟).storeLabels flood) ⟨pathTwo, 1⟩ :=
  ((𝒟).storeLabels_spec flood _).2 flood_accepts_pathTwo

-- Started from its label, the `true`-labeled vertex is on at once, and its successor after one
-- round.
theorem floodInit_pathTwo_one_one : (𝒟).initializedRun floodInit pathTwo 1 1 = 1 := by
  have hstart : (𝒟).initializedRun floodInit pathTwo 0 0 = 1 := by
    rw [DistributedAutomataData.initializedRun_zero, floodInit_initial]
    exact ite_eq_left rfl
  rw [DistributedAutomataData.initializedRun_succ, floodInit_transition]
  exact ite_eq_left (Or.inr ⟨0, ⟨rfl, rfl⟩, hstart⟩)

theorem floodInit_accepts_pathTwo : (𝒟).initializedAccepts floodInit ⟨pathTwo, 1⟩ :=
  ((𝒟).initializedAccepts_spec floodInit _).2 ⟨1, floodInit_pathTwo_one_one⟩

example : (𝒟).accepts ((𝒟).uniformInitialization floodInit) ⟨pathTwo, 1⟩ :=
  ((𝒟).uniformInitialization_spec floodInit _).2 floodInit_accepts_pathTwo

/-! ### Quasi-acyclicity -/

-- Flooding never leaves state `1`, so every closed sequence of its transitions is constant.
example : (𝒟).quasiAcyclic floodInit := by
  rw [DistributedAutomataData.quasiAcyclic_spec]
  intro n q S hclosed hstep i
  have hle : ∀ (p : Fin 2) (T : Set (Fin 2)), p ≤ floodInit.transition p T := by
    intro p T
    by_cases hp : p = 1
    · subst hp
      simp [floodInit]
    · have hp0 : p = 0 := by omega
      subst hp0
      exact Fin.zero_le _
  have hmono : Monotone q := Fin.monotone_iff_le_succ.2 fun j => hstep j ▸ hle _ _
  exact le_antisymm (hclosed ▸ hmono (Fin.le_last i)) (hmono (Fin.zero_le i))

-- The toggle has the cycle `0 → 1 → 0`.
example : ¬ (𝒟).quasiAcyclic toggle := by
  rw [DistributedAutomataData.quasiAcyclic_spec]
  intro h
  have h1 := h 2 (fun i => if i = 1 then 1 else 0) (fun _ => ∅) rfl
    (by simp only [toggle]; decide) 1
  exact absurd h1 (by decide)

end CSLibExtTest.TheoryOfComputation.DistributedAutomata
