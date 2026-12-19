/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.EpsilonNA.SilentDispatchUnion
import Mathlib.Data.List.ReduceOption

/-! # Nullable and nonnullable branches; entry must precede every old move -/

namespace CSLibExtTest.Dispatch

open SilentDispatch

private def nullable : εNFA Bool Unit := ⟨fun _ _ => ∅,Set.univ,Set.univ⟩
private def letter : εNFA Bool Bool where
  start := {false}
  accept := {true}
  step a c := {b | a = false ∧ c = some true ∧ b = true}

example : AtLength (build nullable letter) [] 1 ∧ ¬AtLength (build nullable letter) [] 0 := by
  constructor
  · apply ((union_spectrum _ _).1 _ _).mpr
    exact ⟨0,rfl,Or.inl ⟨(),trivial,(),trivial,[],.nil _,rfl,rfl⟩⟩
  · intro h; obtain ⟨k,hk,_⟩ := ((union_spectrum _ _).1 _ _).mp h; omega

example : AtLength (build nullable letter) [true] 2 := by
  apply ((union_spectrum _ _).1 _ _).mpr
  exact ⟨1,rfl,Or.inr ⟨false,rfl,true,rfl,[some true],
    .cons true _ _ _ _ ⟨rfl,rfl,rfl⟩ (.nil _),rfl,rfl⟩⟩

example : ¬(build nullable letter).IsPath none (some (.inr true)) [some true] := by
  rw [paths]; simp

/-- The branch accepting exactly the one-letter word `[b]`. -/
private def oneLetter (b : Bool) : εNFA Bool Bool where
  start := {false}
  accept := {true}
  step a c := {u | a = false ∧ c = some b ∧ u = true}

private theorem oneLetter_short (b : Bool) {s t : Bool} {cs : List (Option Bool)}
    (h : (oneLetter b).IsPath s t cs) : cs.length ≤ 1 := by
  cases h with
  | nil => simp
  | cons u _ _ c xs hu tail =>
    obtain ⟨rfl, rfl, rfl⟩ := hu
    cases tail with
    | nil => simp
    | cons _ _ _ _ _ hv _ => exact absurd hv.1 (by decide)

private theorem oneLetter_mem (b : Bool) : [b] ∈ (oneLetter b).accepts :=
  (εNFA.mem_accepts_iff_exists_path _).mpr
    ⟨false, true, [some b], rfl, rfl, rfl, .cons true _ _ _ _ ⟨rfl, rfl, rfl⟩ (.nil _)⟩

private theorem oneLetter_not_two (b : Bool) (w : List Bool) (hw : w.length = 2) :
    w ∉ (oneLetter b).accepts := by
  intro h
  obtain ⟨s, t, cs, -, -, hcs, hp⟩ := (εNFA.mem_accepts_iff_exists_path _).mp h
  have hl := oneLetter_short b hp
  subst hcs
  match cs, hl, hw with
  | [], _, hw => simp at hw
  | [c], _, hw => cases c <;> simp at hw

-- Branches accepting the different single letters `true` and `false`: the union accepts each,
-- but not their concatenation.
example : [true] ∈ (build (oneLetter true) (oneLetter false)).accepts ∧
    [false] ∈ (build (oneLetter true) (oneLetter false)).accepts ∧
    [true, false] ∉ (build (oneLetter true) (oneLetter false)).accepts := by
  rw [(union_spectrum _ _).2]
  refine ⟨Or.inl (oneLetter_mem true), Or.inr (oneLetter_mem false), ?_⟩
  rintro (h | h)
  · exact oneLetter_not_two true _ rfl h
  · exact oneLetter_not_two false _ rfl h

/-- A branch whose initial state `false` and final state `true` form a two-edge silent cycle. -/
private def cycle : εNFA Bool Bool where
  start := {false}
  accept := {true}
  step a c := {u | c = none ∧ u = !a}

/-- A branch with no states to start from. -/
private def void : εNFA Bool Unit := ⟨fun _ _ => ∅, ∅, ∅⟩

private theorem flip_parity (m : ℕ) (s : Bool) :
    (if m % 2 = 0 then !s else !!s) = if (m + 1) % 2 = 0 then s else !s := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have : (m + 1) % 2 = 1 := by omega
    simp [hm, this]
  · have : (m + 1) % 2 = 0 := by omega
    simp [hm, this]

private theorem cycle_parity {s t : Bool} {cs : List (Option Bool)} (h : cycle.IsPath s t cs) :
    t = if cs.length % 2 = 0 then s else !s := by
  induction h with
  | nil => simp
  | cons u s' v c xs hu _ ih =>
    obtain ⟨-, rfl⟩ := hu
    rw [ih, List.length_cons, flip_parity]

private theorem cycle_odd {k : ℕ} (h : AtLength cycle [] k) : k % 2 = 1 := by
  obtain ⟨s, hs, t, ht, cs, hp, -, rfl⟩ := h
  obtain rfl : s = false := hs
  obtain rfl : t = true := ht
  have := cycle_parity hp
  rcases Nat.mod_two_eq_zero_or_one cs.length with hm | hm
  · simp [hm] at this
  · exact hm

private theorem cycle_at (n : ℕ) : AtLength cycle [] (2 * n + 1) := by
  have path (m : ℕ) : ∀ s, cycle.IsPath s (if m % 2 = 0 then s else !s)
      (List.replicate m none) := by
    induction m with
    | zero => exact fun s => .nil _
    | succ m ih =>
      intro s
      rw [← flip_parity]
      exact .cons (!s) s _ none _ ⟨rfl, rfl⟩ (ih (!s))
  have hp := path (2 * n + 1) false
  rw [ite_eq_right (by omega)] at hp
  exact ⟨false, rfl, true, rfl, _, hp, List.reduceOption_replicate_none, by simp⟩

-- Silent edges inside the chosen branch count: after the dispatch, the empty word is accepted at
-- lengths `2` and `4`, but not at `1` or `3`.
example : AtLength (build cycle void) [] 2 ∧ AtLength (build cycle void) [] 4 ∧
    ¬AtLength (build cycle void) [] 1 ∧ ¬AtLength (build cycle void) [] 3 := by
  have spec := (union_spectrum cycle void).1 []
  have novoid (k : ℕ) : ¬AtLength void [] k := fun ⟨_, hs, _⟩ => hs
  refine ⟨(spec 2).mpr ⟨1, rfl, Or.inl (cycle_at 0)⟩, (spec 4).mpr ⟨3, rfl, Or.inl (cycle_at 1)⟩,
    fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk, hk' | hk'⟩ := (spec 1).mp h
    · have := cycle_odd hk'; omega
    · exact novoid k hk'
  · obtain ⟨k, hk, hk' | hk'⟩ := (spec 3).mp h
    · have := cycle_odd hk'; omega
    · exact novoid k hk'

end CSLibExtTest.Dispatch
