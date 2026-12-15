/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClausePreparation
import Mathlib.Data.List.Dedup

/-!
# Finite control for preparing a clause of width at most three

Once the machine has read the names and the signs into three slots, its *choices* depend only
on the signs and equality tests between the three words. A template uses indices 3–5 for those
input slots and 0–2 for the fixed auxiliary names. This proof identifies the instantiated
output template with the existing clause preparation function, including tautologies, repeated
literals and all padding cases.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Logic.LegacyPL

/-- The position and sign of a literal in the finite control of a clause scan. -/
abbrev LiteralSlot := Fin 3 × Bool

/-- Two slots store identical signed literals if both their names and their signs match. -/
def sameLiteralSlot (eqName : Fin 3 → Fin 3 → Bool) (a b : LiteralSlot) : Bool :=
  eqName a.1 b.1 && (a.2 == b.2)

/-- Drop a slot if its same signed literal appears later in the clause. -/
def dedupSlots (eqName : Fin 3 → Fin 3 → Bool) : List LiteralSlot → List LiteralSlot
  | [] => []
  | a :: rest => if rest.any (sameLiteralSlot eqName a) then dedupSlots eqName rest
    else a :: dedupSlots eqName rest

/-- Test for two opposite signs on the same variable, using only the slot equality table. -/
def tautologicalSlots (eqName : Fin 3 → Fin 3 → Bool) (slots : List LiteralSlot) : Bool :=
  slots.any fun a => slots.any fun b => sameLiteralSlot eqName (a.1, !a.2) b

/-- The artificial variable name for an input slot in the emission template. -/
def templateSlot (s : LiteralSlot) : ℕ × Bool := (s.1.val + 3, s.2)

/-- Compile the bounded decisions into a template, retaining the existing padding order. -/
def clauseTemplate (eqName : Fin 3 → Fin 3 → Bool) (slots : List LiteralSlot) : CNF :=
  if tautologicalSlots eqName slots then []
  else padClause ((dedupSlots eqName slots).map templateSlot)

/-- Resolve a template name. The first three values are auxiliary names; the next three are
slots for shifted original names. The remaining values are never used by a template. -/
def instantiateTemplate (names : Fin 3 → ℕ) (l : ℕ × Bool) : ℕ × Bool :=
  if h : l.1 - 3 < 3 ∧ 3 ≤ l.1 then (names ⟨l.1 - 3, h.1⟩ + 3, l.2) else l

private theorem instantiate_templateSlot (names : Fin 3 → ℕ) (s : LiteralSlot) :
    instantiateTemplate names (templateSlot s) = reserveLiteral (names s.1, s.2) := by
  have hi := s.1.isLt
  have hsub : s.1.val + 3 - 3 = s.1.val := by omega
  have hb : s.1.val + 3 - 3 < 3 ∧ 3 ≤ s.1.val + 3 := by omega
  change (if h : s.1.val + 3 - 3 < 3 ∧ 3 ≤ s.1.val + 3 then
    (names ⟨s.1.val + 3 - 3, h.1⟩ + 3, s.2) else (s.1.val + 3, s.2)) =
      (names s.1 + 3, s.2)
  rw [dite_eq_left hb]
  have hi' : (⟨s.1.val + 3 - 3, hb.1⟩ : Fin 3) = s.1 := Fin.ext hsub
  rw [hi']

private theorem instantiate_padClause (names : Fin 3 → ℕ) (slots : List LiteralSlot) :
    (padClause (slots.map templateSlot)).map (List.map (instantiateTemplate names)) =
      padClause (slots.map (fun s => reserveLiteral (names s.1, s.2))) := by
  have h₀ (b : Bool) : instantiateTemplate names (0, b) = (0, b) := rfl
  have h₁ (b : Bool) : instantiateTemplate names (1, b) = (1, b) := rfl
  have h₂ (b : Bool) : instantiateTemplate names (2, b) = (2, b) := rfl
  rcases slots with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp [padClause, instantiate_templateSlot, h₀, h₁, h₂, List.map_map, Function.comp_def]

private theorem sameLiteralSlot_eq (eqName : Fin 3 → Fin 3 → Bool) (names : Fin 3 → ℕ)
    (he : ∀ i j, eqName i j = decide (names i = names j)) (a b : LiteralSlot) :
    sameLiteralSlot eqName a b = true ↔ (names a.1, a.2) = (names b.1, b.2) := by
  simp [sameLiteralSlot, he]

private theorem any_same_iff_mem (eqName : Fin 3 → Fin 3 → Bool) (names : Fin 3 → ℕ)
    (he : ∀ i j, eqName i j = decide (names i = names j))
    (a : LiteralSlot) (rest : List LiteralSlot) :
    rest.any (sameLiteralSlot eqName a) = true ↔
      (names a.1, a.2) ∈ rest.map (fun b => (names b.1, b.2)) := by
  rw [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb, ((sameLiteralSlot_eq eqName names he a b).mp h).symm⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb, (sameLiteralSlot_eq eqName names he a b).mpr h.symm⟩

private theorem dedupSlots_map (eqName : Fin 3 → Fin 3 → Bool) (names : Fin 3 → ℕ)
    (he : ∀ i j, eqName i j = decide (names i = names j)) (slots : List LiteralSlot) :
    (dedupSlots eqName slots).map (fun s => (names s.1, s.2)) =
      (slots.map (fun s => (names s.1, s.2))).dedup := by
  induction slots with
  | nil => rfl
  | cons a slots ih =>
    change (if slots.any (sameLiteralSlot eqName a) then dedupSlots eqName slots
      else a :: dedupSlots eqName slots).map (fun s => (names s.1, s.2)) = _
    rw [List.map_cons, List.dedup_cons]
    by_cases h : slots.any (sameLiteralSlot eqName a) = true
    · rw [ite_eq_left h, ite_eq_left ((any_same_iff_mem eqName names he a slots).mp h), ih]
    · have hn := fun hm => h ((any_same_iff_mem eqName names he a slots).mpr hm)
      rw [ite_eq_right h, ite_eq_right hn, List.map_cons, ih]

private theorem tautologicalSlots_eq (eqName : Fin 3 → Fin 3 → Bool) (names : Fin 3 → ℕ)
    (he : ∀ i j, eqName i j = decide (names i = names j)) (slots : List LiteralSlot) :
    tautologicalSlots eqName slots = isTautological (slots.map (fun s => (names s.1, s.2))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [tautologicalSlots, isTautological, List.any_eq_true, List.mem_map,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, hb⟩
    exact ⟨(names a.1, a.2), ⟨a, ha, rfl⟩,
      List.mem_map.mp ((any_same_iff_mem eqName names he (a.1, !a.2) slots).mp
        (List.any_eq_true.mpr hb))⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hb⟩
    exact ⟨a, ha, List.any_eq_true.mp ((any_same_iff_mem eqName names he (a.1, !a.2) slots).mpr
      (List.mem_map.mpr hb))⟩

/-- With a correct equality table, instantiating the finite-control template gives exactly the
prepared clause list. This theorem does not assume anything about the numerical name bounds. -/
theorem instantiate_clauseTemplate (eqName : Fin 3 → Fin 3 → Bool) (names : Fin 3 → ℕ)
    (he : ∀ i j, eqName i j = decide (names i = names j)) (slots : List LiteralSlot) :
    (clauseTemplate eqName slots).map (List.map (instantiateTemplate names)) =
      prepareClause (slots.map (fun s => (names s.1, s.2))) := by
  unfold clauseTemplate prepareClause
  rw [tautologicalSlots_eq eqName names he]
  split
  · rfl
  · rw [instantiate_padClause]
    have h := congrArg (List.map reserveLiteral) (dedupSlots_map eqName names he slots)
    simpa only [List.map_map, Function.comp_def] using congrArg padClause h

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
