/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
import CSLibExt.Computability.CookLevin

/-!
# Finding a word in a framed list on a stack machine

The lookup consumes successive frames and compares their complete payloads with an unchanged
query. It counts the preceding rows in unary. An initially empty success stack gets one marker
on the first match; if no match occurs it stays empty. In particular a binary word representing
an input variable name never serves as a loop counter.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- The loop uses stack 0 for frames, 1 for the query, 2–5 as scratch, 6 for the unary index,
and 7 for the marker. It stops on the first matching frame or the end of the list. -/
noncomputable def lookupStep (l : Fin 8 ↪ K) : Program K Bool :=
  bind (empty (l 0)) fun done =>
    if done then pure false else
      bind (splitFrame (l 0) (l 2) (l 3)) fun _ =>
        bind (equalWord (l 2) (l 1) (l 4) (l 5)) fun found =>
          bind (clear (l 2)) fun _ =>
            if found then bind (pushWord (l 7) [true]) (fun _ => pure false)
            else bind (pushWord (l 6) [true]) (fun _ => pure true)

/-- A bounded-frame lookup, with the result in the unary index and success marker stacks. -/
noncomputable def lookupProgram (l : Fin 8 ↪ K) : Program K Unit := iterate (lookupStep l)

/-- The stack layout promised at the start of a lookup iteration. -/
def LookupReady (l : Fin 8 ↪ K) (S : Store K) (rows : List (List Bool)) (needle : List Bool)
    (seen : ℕ) : Prop :=
  S (l 0) = rows.flatMap delimit ∧ S (l 1) = needle ∧ S (l 2) = [] ∧ S (l 3) = [] ∧
    S (l 4) = [] ∧ S (l 5) = [] ∧ S (l 6) = List.replicate seen true ∧ S (l 7) = []

omit [DecidableEq K] in
private theorem neq_at (l : Fin 8 ↪ K) {i j : Fin 8} (h : i ≠ j) : l i ≠ l j :=
  fun he => h (l.injective he)

private theorem lookup_nonempty (l : Fin 8 ↪ K) (S : Store K) (row needle : List Bool)
    (rows : List (List Bool)) (seen N : ℕ) (hS : LookupReady l S (row :: rows) needle seen)
    (hN : (S (l 0)).length ≤ N) :
    ∃ T, Works (lookupStep l) (5 * N + 12) S (some (decide (row ≠ needle), T)) ∧
      (if row = needle then T (l 6) = List.replicate seen true ∧ T (l 7) = [true]
        else LookupReady l T rows needle (seen + 1)) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hS
  let S' := setTwo S (l 0) (l 2) (rows.flatMap delimit) row
  let U := update S' (l 2) []
  have hsplit : undelimit (S (l 0)) = some (row, rows.flatMap delimit) :=
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr h₀
  have hblock : S (l 0) = delimit row ++ rows.flatMap delimit := h₀
  have hrow : row.length ≤ N := by
    rw [hblock, List.length_append, length_delimit] at hN
    omega
  have hnempty : (S (l 0)).isEmpty = false := by
    rw [hblock]
    have hp : 0 < (delimit row).length := by rw [length_delimit]; omega
    cases hd : delimit row <;> simp_all
  have hEmpty := empty_run (l 0) S
  rw [hnempty] at hEmpty
  have hSplit := splitFrame_run (l 0) (l 2) (l 3)
    (neq_at l (by decide)) (neq_at l (by decide)) (neq_at l (by decide)) S h₃
  rw [hsplit] at hSplit
  have hSplit' : Works (splitFrame (l 0) (l 2) (l 3)) ((S (l 0)).length + 2) S
      (some ((), S')) := by simpa [S', h₂] using hSplit
  have hS' (i : Fin 8) : S' (l i) = if i = 2 then row
      else if i = 0 then rows.flatMap delimit else S (l i) := by
    by_cases hi : i = 2
    · subst i; simp [S', setTwo]
    by_cases hz : i = 0
    · subst i
      simp [S', setTwo, neq_at l (show (0 : Fin 8) ≠ 2 by decide)]
    simp [S', setTwo, hi, hz, neq_at l hi, neq_at l hz]
  have hU (i : Fin 8) : U (l i) = if i = 2 then []
      else if i = 0 then rows.flatMap delimit else S (l i) := by
    by_cases hi : i = 2
    · subst i; simp [U]
    simp [U, hS' i, hi]
  have hd : Distinct4 (l 2) (l 1) (l 4) (l 5) :=
    ⟨neq_at l (by decide), neq_at l (by decide), neq_at l (by decide), neq_at l (by decide),
      neq_at l (by decide), neq_at l (by decide)⟩
  have hCompare := equalWord_run _ _ _ _ hd S' (by simp [hS', h₄]) (by simp [hS', h₅])
  have hClear := clear_run (l 2) S'
  by_cases he : row = needle
  · let T := update U (l 7) (true :: U (l 7))
    have hPush := pushWord_run (l 7) [true] U
    have hLast := bind_some (q := fun _ => pure false) hPush (pure_run false T)
    have hCompare' : Works (equalWord (l 2) (l 1) (l 4) (l 5))
        (3 * row.length + 3) S' (some (true, S')) := by
      simpa [hS', h₁, he] using hCompare
    refine ⟨T, ?_, ?_⟩
    · simp only [he, ne_eq, not_true_eq_false, decide_false]
      unfold lookupStep
      refine (bind_some hEmpty (bind_some hSplit' (bind_some hCompare'
        (bind_some hClear hLast)))).mono ?_
      simp only [hS', ite_true]
      omega
    · simp [he, T, hU, h₆, h₇, neq_at l (show (6 : Fin 8) ≠ 7 by decide)]
  · let T := update U (l 6) (true :: U (l 6))
    have hPush := pushWord_run (l 6) [true] U
    have hLast := bind_some (q := fun _ => pure true) hPush (pure_run true T)
    have hCompare' : Works (equalWord (l 2) (l 1) (l 4) (l 5))
        (3 * row.length + 3) S' (some (false, S')) := by
      simpa [hS', h₁, he] using hCompare
    refine ⟨T, ?_, ?_⟩
    · simp only [he, ne_eq, not_false_eq_true, decide_true]
      unfold lookupStep
      refine (bind_some hEmpty (bind_some hSplit' (bind_some hCompare'
        (bind_some hClear hLast)))).mono ?_
      simp only [hS', ite_true]
      omega
    · have hT (i : Fin 8) : T (l i) =
          if i = 6 then true :: U (l 6) else U (l i) := by
        by_cases hi : i = 6
        · subst i; simp [T]
        · simp [T, hi, neq_at l hi]
      simp [he, LookupReady, hT, hU, h₁, h₃, h₄, h₅, h₆, h₇, List.replicate_succ]

/-- On a well-framed list, the actual machine returns the first matching index, or the list
length if there is no match. The bound is in the input bits and the number of rows. -/
theorem lookupProgram_run (l : Fin 8 ↪ K) (S : Store K) (rows : List (List Bool))
    (needle : List Bool) (seen N : ℕ) (hS : LookupReady l S rows needle seen)
    (hN : (S (l 0)).length ≤ N) :
    ∃ T, Works (lookupProgram l) ((rows.length + 1) * (5 * N + 12)) S (some ((), T)) ∧
      T (l 6) = List.replicate (seen + rows.idxOf needle) true ∧
      T (l 7) = if needle ∈ rows then [true] else [] := by
  induction rows generalizing S seen with
  | nil =>
    have hEmpty : Works (empty (l 0)) 1 S (some (true, S)) :=
      by simpa [hS.1] using empty_run (l 0) S
    have h : Works (lookupStep l) (1 + 1) S (some (false, S)) := by
      unfold lookupStep
      exact bind_some hEmpty (pure_run false S)
    exact ⟨S, (repeat_stop h).mono (by simp), by simpa using hS.2.2.2.2.2.2⟩
  | cons row rows ih =>
    obtain ⟨U, h, hU⟩ := lookup_nonempty l S row needle rows seen N hS hN
    by_cases he : row = needle
    · have hh : Works (lookupStep l) (5 * N + 12) S (some (false, U)) := by simpa [he] using h
      refine ⟨U, (repeat_stop hh).mono ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, one_mul]
        omega
      · simpa [he] using hU
    · have hh : Works (lookupStep l) (5 * N + 12) S (some (true, U)) := by simpa [he] using h
      have hReady : LookupReady l U rows needle (seen + 1) := by simpa [he] using hU
      have hNU : (U (l 0)).length ≤ N := by
        rw [hReady.1]
        rw [hS.1, List.flatMap_cons, List.length_append] at hN
        omega
      obtain ⟨T, hRun, hidx, hflag⟩ := ih U (seen + 1) hReady hNU
      refine ⟨T, (repeat_more hh hRun).mono ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, one_mul]
        omega
      · simpa [List.idxOf_cons, he, Ne.symm he, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
          using And.intro hidx hflag

end Cslib.Complexity.PolynomialEncoding.StackWords
