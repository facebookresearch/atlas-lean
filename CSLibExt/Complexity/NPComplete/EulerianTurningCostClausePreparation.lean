/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Mathlib.Data.List.Dedup

/-!
# Preparing clauses for the Eulerian turning-cost reduction

The combinatorial construction uses triangles on three distinct variables. Clauses from the
canonical 3SAT language may be shorter or repeat a variable. Remove tautologies and repeated
literals, move the original variables away from three auxiliary names, and pad the remaining
short clauses by using all signs on the auxiliary variables. The transformation preserves
satisfaction pointwise, independently of the values given to the auxiliary names.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Logic.LegacyPL

/-- Reserve variables `0`, `1` and `2` by shifting every original variable by three. -/
def reserveLiteral (l : ℕ × Bool) : ℕ × Bool := (l.1 + 3, l.2)

/-- Pad a short clause with all choices of signs on the required auxiliary variables. The
conjunction of these clauses is equivalent to the original clause, for any auxiliary values. -/
def padClause : CNFClause → CNF
  | [] => [[(0, false), (1, false), (2, false)], [(0, false), (1, false), (2, true)],
      [(0, false), (1, true), (2, false)], [(0, false), (1, true), (2, true)],
      [(0, true), (1, false), (2, false)], [(0, true), (1, false), (2, true)],
      [(0, true), (1, true), (2, false)], [(0, true), (1, true), (2, true)]]
  | [a] => [[a, (0, false), (1, false)], [a, (0, false), (1, true)],
      [a, (0, true), (1, false)], [a, (0, true), (1, true)]]
  | [a, b] => [[a, b, (0, false)], [a, b, (0, true)]]
  | ls => [ls]

theorem padClause_satisfies (w : ℕ → Bool) (ls : CNFClause) :
    (padClause ls).Satisfies w ↔ ls.Satisfies w := by
  rcases ls with _ | ⟨a, ls⟩
  · cases h₀ : w 0 <;> cases h₁ : w 1 <;> cases h₂ : w 2 <;>
      simp only [padClause, CNF.satisfies_cons, CNF.satisfies_nil, CNFClause.satisfies_cons,
        CNFClause.satisfies_nil, CNFLiteral.Satisfies, h₀, h₁, h₂] <;> simp
  · rcases ls with _ | ⟨b, ls⟩
    · cases h₀ : w 0 <;> cases h₁ : w 1 <;>
        simp only [padClause, CNF.satisfies_cons, CNF.satisfies_nil, CNFClause.satisfies_cons,
          CNFClause.satisfies_nil, CNFLiteral.Satisfies, h₀, h₁] <;> simp
    · rcases ls with _ | ⟨c, ls⟩
      · cases h₀ : w 0 <;>
          simp only [padClause, CNF.satisfies_cons, CNF.satisfies_nil, CNFClause.satisfies_cons,
            CNFClause.satisfies_nil, CNFLiteral.Satisfies, h₀] <;> simp
      · simp only [padClause, CNF.satisfies_cons, CNF.satisfies_nil, and_true]

/-- Test whether some variable appears with both signs in a clause. -/
def isTautological (ls : CNFClause) : Bool :=
  ls.any fun l => decide ((l.1, !l.2) ∈ ls)

private theorem satisfies_of_isTautological {ls : CNFClause} (h : isTautological ls = true)
    (w : ℕ → Bool) : ls.Satisfies w := by
  obtain ⟨⟨x, b⟩, hx, hn⟩ := List.any_eq_true.mp h
  have hh : (x, !b) ∈ ls := of_decide_eq_true hn
  have hv : w x = b ∨ w x = !b := by cases w x <;> cases b <;> decide
  rcases hv with hb | hb
  · exact ⟨(x, b), hx, hb⟩
  · exact ⟨(x, !b), hh, hb⟩

/-- Discard a tautological clause. Otherwise shift its variable names, remove repeated literals
and pad it to width three. Clauses longer than three are not shortened by this function. -/
def prepareClause (ls : CNFClause) : CNF :=
  if isTautological ls then [] else padClause (ls.dedup.map reserveLiteral)

theorem prepareClause_satisfies (w : ℕ → Bool) (ls : CNFClause) :
    (prepareClause ls).Satisfies w ↔ ls.Satisfies (fun i => w (i + 3)) := by
  unfold prepareClause
  split
  · exact iff_of_true (CNF.satisfies_nil _) (satisfies_of_isTautological ‹_› _)
  · rw [padClause_satisfies]
    constructor
    · rintro ⟨_, hmem, hs⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
      exact ⟨a, List.mem_dedup.mp ha, hs⟩
    · rintro ⟨a, ha, hs⟩
      exact ⟨reserveLiteral a, List.mem_map.mpr ⟨a, List.mem_dedup.mpr ha, rfl⟩, hs⟩

/-- Apply clause preparation to a whole formula, concatenating the lists of padded clauses. -/
def prepareFormula (φ : CNF) : CNF := φ.flatMap prepareClause

theorem prepareFormula_satisfies (w : ℕ → Bool) (φ : CNF) :
    (prepareFormula φ).Satisfies w ↔ φ.Satisfies (fun i => w (i + 3)) := by
  induction φ with
  | nil => simp [prepareFormula]
  | cons c φ ih =>
    change ((prepareClause c) ++ prepareFormula φ).Satisfies w ↔ _
    rw [CNF.satisfies_append, CNF.satisfies_cons, prepareClause_satisfies, ih]

/-- Clause preparation preserves satisfiability. The input direction extends an assignment by
shifting it to the reserved variable names; the output direction restricts to those names. -/
theorem prepareFormula_sat_iff (φ : CNF) : CNFSat (prepareFormula φ) ↔ CNFSat φ := by
  simp only [cnfSat_iff_exists_satisfies, prepareFormula_satisfies]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨fun i => w (i + 3), hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨fun j => w (j - 3), by simpa using hw⟩

private theorem eq_of_eq_variable_of_not_tautological {ls : CNFClause}
    (hnt : isTautological ls ≠ true) {a b : ℕ × Bool} (ha : a ∈ ls) (hb : b ∈ ls)
    (hi : a.1 = b.1) : a = b := by
  apply Prod.ext hi
  by_contra hne
  have hsign : (!a.2) = b.2 := by
    cases ha' : a.2 <;> cases hb' : b.2 <;> simp_all
  have hOpp : (a.1, !a.2) ∈ ls := by
    rw [show (a.1, !a.2) = b from Prod.ext hi hsign]
    exact hb
  exact hnt (List.any_eq_true.mpr ⟨a, ha, decide_eq_true hOpp⟩)

private theorem padClause_ternary (ls : CNFClause) (hlen : ls.length ≤ 3)
    (hnd : (ls.map Prod.fst).Nodup) (hreserved : ∀ a ∈ ls, 3 ≤ a.1) {c : CNFClause}
    (hc : c ∈ padClause ls) : c.length = 3 ∧ (c.map Prod.fst).Nodup := by
  rcases ls with _ | ⟨a, ls⟩
  · simp only [padClause, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have ha : 3 ≤ a.1 := hreserved a (by simp)
    have ha₀ : a.1 ≠ 0 := by omega
    have ha₁ : a.1 ≠ 1 := by omega
    rcases ls with _ | ⟨b, ls⟩
    · simp only [padClause, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp [ha₀, ha₁]
    · have hb₀ : b.1 ≠ 0 := by have := hreserved b (by simp); omega
      rcases ls with _ | ⟨d, ds⟩
      · have hab : a.1 ≠ b.1 := by simpa using hnd
        simp only [padClause, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp [ha₀, hb₀, hab]
      · have hds : ds = [] := List.length_eq_zero_iff.mp (by
          simp only [List.length_cons] at hlen
          omega)
        subst ds
        simp only [padClause, List.mem_singleton] at hc
        subst c
        exact ⟨rfl, hnd⟩

/-- Preparing a clause of width at most three produces only clauses with three distinct variables.
In particular, a triangle built from an output clause never has a loop. -/
theorem prepareClause_ternary {ls c : CNFClause} (hlen : ls.length ≤ 3)
    (hc : c ∈ prepareClause ls) : c.length = 3 ∧ (c.map Prod.fst).Nodup := by
  unfold prepareClause at hc
  split at hc
  · exact (List.not_mem_nil hc).elim
  · rename_i hnt
    apply padClause_ternary _ _ _ _ hc
    · rw [List.length_map]
      exact Nat.le_trans (List.dedup_sublist ls).length_le hlen
    · change ((ls.dedup.map reserveLiteral).map Prod.fst).Pairwise (· ≠ ·)
      rw [List.pairwise_map, List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (List.nodup_dedup ls)
      intro a b ha hb hne hv
      apply hne
      apply eq_of_eq_variable_of_not_tautological hnt (List.mem_dedup.mp ha) (List.mem_dedup.mp hb)
      change a.1 + 3 = b.1 + 3 at hv
      omega
    · intro a ha
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      change 3 ≤ b.1 + 3
      omega

/-- If all input clauses have width at most three, every prepared clause contains exactly three
literals on distinct variables. -/
theorem prepareFormula_ternary {φ : CNF} (hlen : ∀ ls ∈ φ, ls.length ≤ 3)
    {c : CNFClause} (hc : c ∈ prepareFormula φ) : c.length = 3 ∧ (c.map Prod.fst).Nodup := by
  obtain ⟨ls, hls, hc⟩ := List.mem_flatMap.mp hc
  exact prepareClause_ternary (hlen ls hls) hc

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
