/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Verifier
public import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Obstruction
public import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Reversal

/-!
# Rectangular input and three distinct outcomes

The declared width is explicit, so a matrix with no rows still retains its original
column universe. Reject ragged input with its first offending row. A valid but
impossible matrix returns count zero and no order; zero columns instead give the
unique empty order. No matrix entries are flipped or discarded to obtain an answer.
-/

public section
namespace Cslib.Algorithms.Lean.ConsecutiveOnes
open Finset

/-- **First row whose length differs from the declared width.** `ragged n rows` is the index of the
first row whose length is not `n`, or `none` if there is none.

Source: rectangular shape check for the raw Boolean matrix. -/
@[expose] def ragged (n : ℕ) (rows : List (List Bool)) := rows.findIdx? (fun r => r.length != n)

/-- **Shape check.** `ragged n rows = none` exactly when every row has length `n`;
`ragged n rows = some i` exactly when row `i` exists, its length is not `n`, and every earlier row
has length `n`.

Source: `List.findIdx?` first-match specification. -/
theorem ragged_spec (n : ℕ) (rows : List (List Bool)) :
    (ragged n rows = none ↔ ∀ r ∈ rows, r.length = n) ∧
      ∀ i, ragged n rows = some i ↔ ∃ h : i < rows.length, rows[i].length ≠ n ∧
        ∀ j (lt : j < i), (rows[j]'(lt.trans h)).length = n := by
  simp [ragged,List.findIdx?_eq_none_iff,List.findIdx?_eq_some_iff_getElem]

/-- **Read the original cells, indexed by row and column ID.** `cells n rows r c` is entry `c`
(counting from `0`) of row `r`, read as `false` when row `r` has at most `c` entries; on rows of
length `n` this is the actual entry (`cells_eq`).

Source: defined here (direct list matrix interpretation). -/
@[expose] def cells (n : ℕ) (rows : List (List Bool)) (r : Fin rows.length) (c : Fin n) :=
  (rows.get r).getD c false

/-- **Accepted rows supply their actual indexed entries.** If every row has length `n`, then
`cells n rows r c` is entry `c` of row `r`.

Source: bounded indexing within each shape-checked original row. -/
theorem cells_eq (n : ℕ) (rows : List (List Bool)) (ok : ∀ row ∈ rows, row.length = n)
    (r : Fin rows.length) (c : Fin n) : cells n rows r c =
      (rows.get r)[c.val]'(by rw [ok _ (List.get_mem ..)]; exact c.isLt) := by
  have bound : c.val < (rows.get r).length := by rw [ok _ (List.get_mem rows r)]; exact c.isLt
  rw [cells,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]; rfl

/-- **Solve the unmodified raw matrix, or report its first malformed row.** `solveRows n rows` is
`error i` when `ragged n rows = some i`, and otherwise `ok (solve (cells n rows))`.

Source: exact positional recognition after checking rectangular input. -/
@[expose] def solveRows (n : ℕ) (rows : List (List Bool)) : Except ℕ (ℕ × Option (List (Fin n))) :=
  match ragged n rows with
  | some i => .error i
  | none => .ok (solve (cells n rows))

open Classical in
/-- **Every well-formed raw input yields the exact count, and a verifiable witness when one
exists.** `solveRows n rows` returns `error i` exactly when `ragged n rows = some i`, the index of
the first row whose length is not `n`. When every row has length `n`, it returns `ok (s, o)` where
`s` is the number of permutations `σ` with `Accepts (cells n rows) σ`, `o` is an order exactly when
such a `σ` exists, and any returned order passes `verify`.

Source: positional recognition, exact permutation count and direct verifier proved here. -/
theorem solveRows_spec (n : ℕ) (rows : List (List Bool)) :
    (∀ i, solveRows n rows = .error i ↔ ragged n rows = some i) ∧
      ∀ _ : ∀ row ∈ rows, row.length = n, ∃ s o, solveRows n rows = .ok (s,o) ∧
        s = (univ.filter (Accepts (cells n rows))).card ∧
        (o.isSome ↔ ∃ σ, Accepts (cells n rows) σ) ∧ ∀ l, o = some l → verify (cells n rows) l := by
  constructor
  · intro i; cases e : ragged n rows <;> simp [solveRows,e]
  · intro ok; have shape := (ragged_spec n rows).1.mpr ok
    obtain ⟨sc,present,spec⟩ := solve_spec (cells n rows)
    refine ⟨_,_,by rw [solveRows,shape],sc,present,?_⟩
    intro l h; obtain ⟨σ,rfl,accept⟩ := spec _ h
    exact (verify_iff ..).mpr ((valid_order ..).mpr accept)

end Cslib.Algorithms.Lean.ConsecutiveOnes
