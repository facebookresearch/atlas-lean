/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostVariables

/-!
# A finite triangular presentation of a CNF formula

The graph reduction draws one triangle for every prepared clause. The vertices of each triangle
are three distinct members of the finite variable set, while the polarity labels are kept on
its corners. This module connects that finite representation to the canonical CNF semantics.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Logic.LegacyPL

/-- A clause on three distinct variables, indexed by the three corners of a triangle. -/
structure ClauseTriangle (n : ℕ) where
  /-- The variable and polarity at each corner. -/
  literal : Fin 3 → Fin n × Bool
  /-- All three corner variables are distinct. -/
  distinct : Function.Injective (fun i => (literal i).1)

namespace ClauseTriangle

/-- Package a ternary clause whose variable names are already within the finite range. -/
def ofClause {n : ℕ} (c : CNFClause) (hw : c.length = 3) (hd : (c.map Prod.fst).Nodup)
    (hb : ∀ l ∈ c, l.1 < n) : ClauseTriangle n where
  literal i :=
    let k := i.cast hw.symm
    let l := c.get k
    (⟨l.1, hb l (List.get_mem c k)⟩, l.2)
  distinct := by
    intro i j h
    apply Fin.ext
    have hi : i.val < (c.map Prod.fst).length := by simp [hw]
    have hj : j.val < (c.map Prod.fst).length := by simp [hw]
    apply hd.eq_of_getElem_eq hi hj
    simp only [List.getElem_map]
    exact congrArg Fin.val h

/-- An assignment satisfies a triangle clause when it satisfies its literal at some corner. -/
def Satisfies {n : ℕ} (a : Fin n → Bool) (c : ClauseTriangle n) : Prop :=
  ∃ i, a (c.literal i).1 = (c.literal i).2

/-- The finite triangle and its list of literals have the same satisfaction predicate. -/
theorem ofClause_satisfies {n : ℕ} (c : CNFClause) (hw : c.length = 3)
    (hd : (c.map Prod.fst).Nodup) (hb : ∀ l ∈ c, l.1 < n) (a : ℕ → Bool) :
    (ofClause c hw hd hb).Satisfies (fun i => a i.val) ↔ c.Satisfies a := by
  constructor
  · rintro ⟨i, hi⟩
    let k := i.cast hw.symm
    exact ⟨c.get k, List.get_mem c k, hi⟩
  · rintro ⟨l, hl, hs⟩
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hl
    let i : Fin 3 := ⟨k, hw ▸ hk⟩
    refine ⟨i, ?_⟩
    change a c[k].1 = c[k].2
    rw [he]
    exact hs

end ClauseTriangle

/-- A formula whose clauses are indexed triangles on one finite variable set. -/
abbrev TriangleFormula (n : ℕ) := List (ClauseTriangle n)

/-- Convert compact, ternary clauses to a list of clause triangles. -/
def triangleFormula {n : ℕ} (φ : CNF)
    (ht : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup)
    (hb : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) : TriangleFormula n :=
  φ.attach.map fun (c : {c // c ∈ φ}) =>
    ClauseTriangle.ofClause c.val (ht c.val c.prop).1 (ht c.val c.prop).2 (hb c.val c.prop)

/-- Triangle preparation preserves clause satisfaction for every assignment on natural names. -/
theorem triangleFormula_satisfies {n : ℕ} (φ : CNF)
    (ht : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup)
    (hb : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) (a : ℕ → Bool) :
    (∀ t ∈ triangleFormula φ ht hb, t.Satisfies (fun i => a i.val)) ↔ φ.Satisfies a := by
  constructor
  · intro h c hc
    let z : {c // c ∈ φ} := ⟨c, hc⟩
    exact (ClauseTriangle.ofClause_satisfies c (ht c hc).1 (ht c hc).2 (hb c hc) a).mp
      (h _ (by
        unfold triangleFormula
        exact List.mem_map.mpr ⟨z, List.mem_attach _ _, rfl⟩))
  · intro h t hmem
    unfold triangleFormula at hmem
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hmem
    exact (ClauseTriangle.ofClause_satisfies _ _ _ _ _).mpr (h c.val c.prop)

/-- Satisfiability is equivalent to an assignment on the finite triangle variables. -/
theorem triangleFormula_sat_iff {n : ℕ} (φ : CNF)
    (ht : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup)
    (hb : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) :
    (∃ a : Fin n → Bool, ∀ t ∈ triangleFormula φ ht hb, t.Satisfies a) ↔ CNFSat φ := by
  rw [cnfSat_iff_exists_satisfies]
  constructor
  · rintro ⟨a, ha⟩
    let ext (i : ℕ) := if h : i < n then a ⟨i, h⟩ else false
    refine ⟨ext, (triangleFormula_satisfies φ ht hb ext).mp ?_⟩
    have he : (fun i : Fin n => ext i.val) = a := by
      funext i
      simp [ext, i.isLt]
    rw [he]
    exact ha
  · rintro ⟨a, ha⟩
    exact ⟨fun i => a i.val, (triangleFormula_satisfies φ ht hb a).mpr ha⟩

/-- Prepare an arbitrary CNF whose clauses have at most three literals for the graph construction:
remove and pad clauses, compact variable names, and package the three distinct corners. -/
def prepareTriangles (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    TriangleFormula (occurringVars (prepareFormula φ)).length :=
  triangleFormula (compactFormula (prepareFormula φ))
    (fun _ hc => compactFormula_ternary (fun _ h => prepareFormula_ternary hw h) hc)
    (fun _ hc _ hl => compactFormula_variable_lt hc hl)

/-- The prepared triangles admit a satisfying assignment exactly when the original formula does. -/
theorem prepareTriangles_sat_iff (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (∃ a : Fin (occurringVars (prepareFormula φ)).length → Bool,
      ∀ t ∈ prepareTriangles φ hw, t.Satisfies a) ↔ CNFSat φ := by
  unfold prepareTriangles
  rw [triangleFormula_sat_iff, compactFormula_sat_iff, prepareFormula_sat_iff]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
