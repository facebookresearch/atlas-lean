/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseTemplate
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostLoopBounds

/-!
# Finite bounds for the clause preparation templates

For a valid short clause, each template asks for at most eight rows of three literals. Its
name tags are restricted to the three stored names and the three fixed auxiliary names.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Logic.LegacyPL

private theorem mem_dedupSlots (eqName : Fin 3 → Fin 3 → Bool) (slots : List LiteralSlot)
    {s : LiteralSlot} (hs : s ∈ dedupSlots eqName slots) : s ∈ slots := by
  induction slots with
  | nil => exact hs
  | cons a slots ih =>
    unfold dedupSlots at hs
    split at hs
    · exact List.mem_cons_of_mem _ (ih hs)
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hs)

private theorem padClause_names_lt (ls : CNFClause) (h : ∀ t ∈ ls, t.1 < 6)
    {row : CNFClause} (hr : row ∈ padClause ls) {t : ℕ × Bool} (ht : t ∈ row) : t.1 < 6 := by
  rcases ls with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp only [padClause, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl | rfl <;> decide
  · have ha := h a List.mem_cons_self
    simp only [padClause, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl | rfl <;> first | exact ha | decide
  · have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [padClause, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl | rfl <;> first | exact ha | exact hb | decide
  · have he : row = a :: b :: c :: rest := List.mem_singleton.mp hr
    subst row
    exact h t ht

/-- Each literal tag in a clause template is one of the six expected tags. -/
theorem clauseTemplate_names_lt (eqName : Fin 3 → Fin 3 → Bool) (slots : List LiteralSlot)
    {row : CNFClause} (hr : row ∈ clauseTemplate eqName slots) {lit : ℕ × Bool}
    (hl : lit ∈ row) : lit.1 < 6 := by
  unfold clauseTemplate at hr
  split at hr
  · exact (List.not_mem_nil hr).elim
  · refine padClause_names_lt _ ?_ hr hl
    intro t ht
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp ht
    have hs := s.1.isLt
    change s.1.val + 3 < 6
    omega

/-- The runtime compiler needs at most eight rows of three valid literal tags. -/
theorem clauseTemplate_bounds (eqName : Fin 3 → Fin 3 → Bool) (slots : List LiteralSlot)
    (names : Fin 3 → ℕ) (he : ∀ i j, eqName i j = decide (names i = names j))
    (hs : slots.length ≤ 3) :
    (clauseTemplate eqName slots).length ≤ 8 ∧
      ∀ row ∈ clauseTemplate eqName slots, row.length = 3 ∧ ∀ lit ∈ row, lit.1 < 6 := by
  have h := instantiate_clauseTemplate eqName names he slots
  have hlen : (slots.map (fun s => (names s.1, s.2))).length ≤ 3 := by simpa using hs
  have hcount := prepareClause_length_le (slots.map (fun s => (names s.1, s.2)))
  rw [← h, List.length_map] at hcount
  refine ⟨hcount, fun row hr => ⟨?_, fun lit hl => clauseTemplate_names_lt eqName slots hr hl⟩⟩
  have hmem : row.map (instantiateTemplate names) ∈ prepareClause
      (slots.map (fun s => (names s.1, s.2))) := by
    rw [← h]
    exact List.mem_map_of_mem hr
  simpa only [List.length_map] using (prepareClause_ternary hlen hmem).1

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
