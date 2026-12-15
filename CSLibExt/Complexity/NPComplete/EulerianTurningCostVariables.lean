/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClausePreparation
import Mathlib.Data.List.Basic

/-!
# Numbering the occurring variables of a CNF formula

Variable names are binary natural numbers. A construction that allocates vertices up to the
largest numeric name need not have polynomial size in the encoded input length. Number only those
variables that occur, preserving literal signs and the distinctness of names within each clause.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Logic.LegacyPL

/-- The list of occurring variable names, with repetitions removed. -/
def occurringVars (φ : CNF) : List ℕ := (φ.flatMap fun c => c.map Prod.fst).dedup

/-- Each literal's variable name occurs in the list of variables of its formula. -/
theorem mem_occurringVars {φ : CNF} {c : CNFClause} {l : ℕ × Bool} (hc : c ∈ φ)
    (hl : l ∈ c) : l.1 ∈ occurringVars φ :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)

/-- Numbering the occurring variables uses at most one index per literal occurrence. -/
theorem occurringVars_length_le (φ : CNF) :
    (occurringVars φ).length ≤ (φ.map List.length).sum := by
  have h := (List.dedup_sublist (φ.flatMap fun c => c.map Prod.fst)).length_le
  simpa only [occurringVars, List.length_flatMap, List.length_map] using h

/-- Replace a variable by its index in the given list, retaining its literal sign. The index of
an absent variable is the length of the list; only occurring variables are used below. -/
def compactLiteral (vars : List ℕ) (l : ℕ × Bool) : ℕ × Bool := (vars.idxOf l.1, l.2)

/-- Rename the occurring variables of the entire formula to their list indices. -/
def compactFormula (φ : CNF) : CNF := φ.map fun c => c.map (compactLiteral (occurringVars φ))

private theorem map_compactLiteral_satisfies (vars : List ℕ) (c : CNFClause) (w : ℕ → Bool) :
    CNFClause.Satisfies w (c.map (compactLiteral vars)) ↔
      c.Satisfies (fun i => w (vars.idxOf i)) := by
  constructor
  · rintro ⟨_, hl, hs⟩
    obtain ⟨l, hlo, rfl⟩ := List.mem_map.mp hl
    exact ⟨l, hlo, hs⟩
  · rintro ⟨l, hl, hs⟩
    exact ⟨compactLiteral vars l, List.mem_map.mpr ⟨l, hl, rfl⟩, hs⟩

/-- Interpreting an assignment on compact indices as an assignment on the original names
preserves satisfaction of the entire formula. -/
theorem compactFormula_satisfies (φ : CNF) (w : ℕ → Bool) :
    (compactFormula φ).Satisfies w ↔ φ.Satisfies (fun i => w ((occurringVars φ).idxOf i)) := by
  constructor
  · intro h c hc
    exact (map_compactLiteral_satisfies _ _ _).mp
      (h _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  · intro h cs hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    exact (map_compactLiteral_satisfies _ _ _).mpr (h _ hc)

/-- The original formula and its compact renaming are equisatisfiable. -/
theorem compactFormula_sat_iff (φ : CNF) : CNFSat (compactFormula φ) ↔ CNFSat φ := by
  simp only [cnfSat_iff_exists_satisfies, compactFormula_satisfies]
  constructor
  · rintro ⟨w, h⟩
    exact ⟨fun i => w ((occurringVars φ).idxOf i), h⟩
  · rintro ⟨w, h⟩
    refine ⟨fun j => w ((occurringVars φ)[j]?.getD 0), fun c hc => ?_⟩
    obtain ⟨l, hl, hs⟩ := h c hc
    refine ⟨l, hl, ?_⟩
    change w (((occurringVars φ)[(occurringVars φ).idxOf l.1]?).getD 0) = l.2
    rw [List.getElem?_idxOf (mem_occurringVars hc hl)]
    exact hs

/-- Every literal in the compact formula has an index below the number of occurring variables. -/
theorem compactFormula_variable_lt {φ : CNF} {c : CNFClause} {l : ℕ × Bool}
    (hc : c ∈ compactFormula φ) (hl : l ∈ c) : l.1 < (occurringVars φ).length := by
  obtain ⟨co, hco, rfl⟩ := List.mem_map.mp hc
  obtain ⟨lo, hlo, rfl⟩ := List.mem_map.mp hl
  exact List.idxOf_lt_length_of_mem (mem_occurringVars hco hlo)

private theorem occurringVars_idxOf_injectiveOn {φ : CNF} {a b : ℕ}
    (ha : a ∈ occurringVars φ) (hb : b ∈ occurringVars φ)
    (h : (occurringVars φ).idxOf a = (occurringVars φ).idxOf b) : a = b := by
  have hget := List.getElem?_idxOf ha
  rw [h, List.getElem?_idxOf hb] at hget
  exact (Option.some.inj hget).symm

/-- Each compact clause has the same width and retains distinct variable names when the original
clause has distinct names, in particular for a prepared ternary formula. -/
theorem compactFormula_ternary {φ : CNF}
    (hφ : ∀ co ∈ φ, co.length = 3 ∧ (co.map Prod.fst).Nodup) {c : CNFClause}
    (hc : c ∈ compactFormula φ) : c.length = 3 ∧ (c.map Prod.fst).Nodup := by
  obtain ⟨co, hco, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hlen, hn⟩ := hφ co hco
  refine ⟨by simpa only [List.length_map] using hlen, ?_⟩
  change ((co.map (compactLiteral (occurringVars φ))).map Prod.fst).Pairwise (· ≠ ·)
  rw [List.pairwise_map, List.pairwise_map]
  have hp : co.Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.mp hn
  apply List.Pairwise.imp_of_mem _ hp
  intro a b ha hb hne heq
  exact hne (occurringVars_idxOf_injectiveOn (mem_occurringVars hco ha)
    (mem_occurringVars hco hb) heq)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
