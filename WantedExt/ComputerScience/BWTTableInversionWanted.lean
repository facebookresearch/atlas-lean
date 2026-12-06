/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Indexing.BWT
public import Mathlib.Logic.Function.Iterate

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.BWT

/-- The last column of a rotation matrix, with letters lifted to `WithBot` without
appending a sentinel. -/
def cyclicLastColumn {α : Type*} (rows : List (List (WithBot α))) : List (WithBot α) :=
  rows.map fun row => row.getLastD ⊥

/-- The row obtained by moving the current row's last letter to its front. -/
def rotationLF {α : Type*} [LinearOrder α] (rows : List (List (WithBot α))) (r : ℕ) : ℕ :=
  let row := rows.getD r []
  rows.idxOf (row.rotate (row.length - 1))

/-- Table-driven LF inversion for a primitive word over a linearly ordered alphabet.
Primitivity is expressed by nonemptiness and distinct cyclic rotations. The matrix contains
all rotations in lexicographic order, and `I` is the row containing the original word.
With `C[c]` counting last-column letters strictly below `c` and `P[r]` counting occurrences
of the current letter strictly before row `r`, the geometric LF permutation satisfies
`T r = C[L[r]] + P[r] = lf L r`. Its iterates from `I` recover the word backwards.

The representation bridge `invert_bwt` gives `invert (bwt w) = w.map WithBot.some`,
so `hmatrix` specifies exactly the unsentinelled rotations of the lifted word. This matrix
has `w.length` rows; lifting the alphabet adds no letter. The existing `countLess`, `rank`,
and `lf` therefore apply without changing the primitive-word convention.

Sources: M. Burrows and D. J. Wheeler, *A Block-sorting Lossless Data Compression Algorithm*,
Digital Systems Research Center Research Report 124, 1994; M. Crochemore, J. Désarménien
and D. Perrin, *A note on the Burrows-Wheeler transformation*, Theoretical Computer Science
332(1–3), 2005, pp. 567–572, Sections 2–3. -/
theorem_wanted rotationLF_table_inversion {α : Type*} [LinearOrder α] (w : List α)
    (hprimitive : w ≠ [] ∧ w.cyclicPermutations.Nodup) (rows : List (List (WithBot α)))
    (hmatrix : rows.Perm (invert (bwt w)).cyclicPermutations)
    (hsorted : rows.Pairwise (· ≤ ·)) (I : ℕ) (hI : rows[I]? = some (w.map WithBot.some)) :
    let n := w.length
    let L := cyclicLastColumn rows
    let C := countLess L
    let P := fun r => rank L (L.getD r ⊥) r
    let T := rotationLF rows
    L.length = n ∧ I < n ∧
      (∀ r : ℕ, r < n → T r < n ∧ T r = lf L r ∧
        T r = C (L.getD r ⊥) + P r) ∧
      (∀ i : ℕ, i < n → (T^[i]) I < n ∧
        (w.map WithBot.some).getD (n - 1 - i) ⊥ = L.getD ((T^[i]) I) ⊥)

end Cslib.Bioinformatics.Indexing.BWT
