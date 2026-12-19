/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Recurrence

/-!
# Tabulation by span of the first pair of positions

An inner shell has smaller horizontal span, so a layer reads only earlier rows. One
row per candidate shell stores an attaining chain inside that shell; the root is a
separate query. The algorithm does not enumerate the sublists or palindromes of either
word. Its list-backed scans do not implement a geometric range-search acceleration.
-/

public section
namespace Cslib.Algorithms.Lean.CommonPalindrome
open List

/-- **Store one positional answer per four-coordinate shell.** The value is the
interior chain, not including the two outer positions of the key.

Source: witness table representation here. -/
abbrev Bank (n m : ℕ) := List ((Pos n m × Pos n m) × List (Pos n m))

private def get {n m} (T : Bank n m) (s : Pos n m × Pos n m) := (T.lookup s).getD []

/-- **Build all rows of width less than `k`.** Keeping earlier rows permits an update
to jump over unused coordinates in either input. A shell is processed at its own width,
not once for every possible output word or choice of center.

Source: width-ordered dynamic program for the nested matches of Chowdhury et al., §4.1. -/
def table {n m} (ps : List (Pos n m)) (ss : List (Pos n m × Pos n m)) : ℕ → Bank n m
  | 0 => []
  | k+1 => let prev := table ps ss k
           let batch := ss.filter (fun s => width s = k)
           (batch.map (fun s => (s,step ps ss (some s) (get prev)))) ++ prev

private theorem read_batch {n m} (rows : List (Pos n m × Pos n m))
    (f : Pos n m × Pos n m → List (Pos n m)) (T : Bank n m) (s) :
    get ((rows.map (fun q => (q,f q))) ++ T) s = if s ∈ rows then f s else get T s := by
  induction rows with
  | nil => simp
  | cons a l ih =>
    by_cases eq : a = s
    · subst a; simp [get]
    · have neq : (s == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
      simpa only [get, List.map_cons,List.cons_append,List.lookup_cons,neq,List.mem_cons,
        eq_false (Ne.symm eq),false_or] using ih

/-- **Previously completed entries are exact for their open subrectangles.** Each
answer retains a maximum-length alignment of original occurrences in both words.

Source: induction over the actual table, using strict descent of the shell width. -/
theorem table_spec {α : Type*} [DecidableEq α] (x y : List α) (k : ℕ) :
    let ps := matchGrid x y; let ss := shells x ps
    ∀ s ∈ ss, width s < k → Optimal x y (some s) (((table ps ss k).lookup s).getD []) := by
  let ps := matchGrid x y; let ss := shells x ps
  change ∀ s ∈ ss, width s < k → Optimal x y (some s) (get (table ps ss k) s)
  induction k with
  | zero => intro s _ h; omega
  | succ k ih =>
    intro s ms lt; rw [table,read_batch]; split
    next mem =>
      have equal : width s = k := by simpa using (List.mem_filter.mp mem).2
      apply step_spec x y _ _ ps ss rfl rfl; intro t mt left right
      have ord := ((mem_shells x ps t.1 t.2).mp mt).2.2.1
      exact ih t mt (equal ▸ width_lt left right ord)
    next no => apply ih s ms; by_contra! hi; exact no (List.mem_filter.mpr ⟨ms,by simp; omega⟩)

/-- **Evaluate a query using the shared table of all shell interiors.** `none` queries
the complete two words. Any supplied pair of corners restricts the query to positions strictly
between them; the corners need not match. No sentinel or inhabited alphabet is needed.

Source: completion of the width-ordered recurrence here. -/
@[expose] def query {α : Type*} [DecidableEq α] (x y : List α) (b : Window x.length y.length) :=
  let ps := matchGrid x y; let ss := shells x ps; let T := table ps ss x.length
  step ps ss b (fun s => (T.lookup s).getD [])

/-- **A query is sound and dominates all feasible alignments in its window.**

Source: completeness of the stored shell rows and the window recurrence proved here. -/
theorem query_spec {α : Type*} [DecidableEq α] (x y : List α) (b) :
    Optimal x y b (query x y b) := by
  unfold query; dsimp only
  apply step_spec x y b _ _ _ rfl rfl; intro s ms _ _
  apply table_spec x y x.length s ms
  have top := s.2.1.isLt; unfold width; omega

private theorem split_lengths {n m} (ss : List (Pos n m × Pos n m)) (k) :
    (ss.filter (fun s => width s = k)).length + (ss.filter (fun s => width s < k)).length =
      (ss.filter (fun s => width s < k+1)).length := by
  induction ss with
  | nil => simp
  | cons a l ih =>
    rcases Nat.lt_trichotomy (width a) k with below|same|above
    · simp [below,below.ne,below.trans (Nat.lt_succ_self _)]; omega
    · simp [same]; omega
    · have beyond := Nat.not_lt.mpr above; have strict := above.asymm
      simpa [above.ne',beyond,strict] using ih

/-- **The table stores one row per occurrence of a supplied shell of smaller width.**
Duplicate keys in the input list give duplicate rows. When the shell list is constructed
with `shells x (matchGrid x y)`, its length is at most the square of the number of matches.
This counts records, not the storage for their witnesses or the cost of lookups.

Source: exact count for the materialized table proved here. -/
theorem table_length {n m} (ps : List (Pos n m)) (ss : List (Pos n m × Pos n m)) (k) :
    (table ps ss k).length = (ss.filter (fun s => width s < k)).length := by
  induction k with
  | zero => simp [table]
  | succ k ih => simp only [table,length_append,length_map,ih]; exact split_lengths ss k

end Cslib.Algorithms.Lean.CommonPalindrome
