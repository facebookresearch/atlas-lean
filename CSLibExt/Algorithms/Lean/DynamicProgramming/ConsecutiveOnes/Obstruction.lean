/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes

/-!
# Checkable certificates that no common column order exists

A family of dead remaining-column sets certifies impossibility if it contains the start,
excludes the completed state, and is closed under *every* permitted next-column choice.
One bad proposed permutation, by contrast, only certifies that particular order fails.
-/

public section
namespace Cslib.Algorithms.Lean.ConsecutiveOnes
open Finset
variable {n : ℕ}

/-- **Verify a proposed family of impossible subsets using only the original row
constraints.** No count or answer from the optimizer is used by the checker.

Source: inductive obstruction in the admissible-transition subset graph. -/
@[expose] def checkDead (rows : List (Finset (Fin n))) (D : Finset (Finset (Fin n))) :=
  decide (univ ∈ D ∧ ∅ ∉ D ∧ ∀ T ∈ D, ∀ x ∈ T, Allows rows T x → T.erase x ∈ D)

/-- **Any accepted negative certificate rules out every valid original-column order.**
Every valid move would stay inside the certificate, but the completed empty subset is
outside. This is stronger than finding a gap in a single permutation.

Source: finite path invariance under the exact boundary recurrence. -/
theorem checkDead_sound {rows : List (Finset (Fin n))} {D} (ok : checkDead rows D) :
    ¬∃ l, Valid rows univ l := by
  obtain ⟨start,empty,closed⟩ := of_decide_eq_true ok
  have bad (l : List (Fin n)) (T : Finset (Fin n)) (mem : T ∈ D) : ¬Valid rows T l := by
    induction l generalizing T with
    | nil =>
      intro h; have eq := h.2.1; simp only [List.toFinset_nil] at eq; exact empty (eq.symm ▸ mem)
    | cons x l ih => intro valid; obtain ⟨mx,allow,rest⟩ := (valid_cons ..).mp valid
                     exact ih _ (closed T mem x mx allow) rest
  rintro ⟨l,h⟩; exact bad l univ start h

/-- **Construct the family of zero-count subsets** from the fully materialized table.
It may be larger than a minimal obstruction. It is not asserted to be a forbidden
submatrix or a linear-size PQ-tree certificate.

Source: zero-completion boundary states of the exact counting recurrence here. -/
@[expose] def dead (rows : List (Finset (Fin n))) :=
  let B := build rows n
  univ.filter (fun T => count B T = 0)

/-- **The constructed negative certificate passes exactly on infeasible instances.**
The independent verifier therefore does not need to trust the method that proposed
the dead-set family.

Source: exact subset counts and the extension lemma `valid_cons`. -/
theorem checkDead_complete (rows : List (Finset (Fin n))) :
    checkDead rows (dead rows) ↔ ¬∃ l, Valid rows univ l := by
  refine ⟨checkDead_sound,?_⟩; intro no
  have mem (T : Finset (Fin n)) : T ∈ dead rows ↔ ¬∃ l, Valid rows T l := by
    simp only [dead,mem_filter,mem_univ,true_and,
      count_correct _ _ _ (by simpa using card_le_univ T)]
    rw [card_eq_zero,eq_empty_iff_forall_notMem]; simp [mem_family]
  apply decide_eq_true; refine ⟨(mem _).mpr no,?_,?_⟩
  · intro h; exact (mem _).mp h ⟨[],(valid_empty ..).mpr rfl⟩
  · intro T h x m allow; apply (mem _).mpr; rintro ⟨l,ok⟩
    exact (mem _).mp h ⟨x::l,(valid_cons ..).mpr ⟨m,allow,ok⟩⟩

end Cslib.Algorithms.Lean.ConsecutiveOnes
