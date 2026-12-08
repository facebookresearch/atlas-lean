/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic

/-!
# Alignment matrices of reads

An alignment matrix records `m` sequencing reads (rows) against `n` variant sites (columns): the
entry of row `i` at column `j` is a symbol of the column's alphabet `Σ_j`, or a gap `-` where
read `i` says nothing about site `j`, and no row or column consists of gaps only. A row is active
at a column between its first and its last non-gap entry, and terminal at the column of its last
non-gap entry, or at the last column. A bipartition `(B¹, B²)` of a set of rows is a pair of
disjoint sets with that union, and two bipartitions are compatible when they put their common
rows on the same sides (Ebler, Haukness, Pesout, Marschall and Paten, *Genome Biology* 20 (2019)
116, Methods, "Alignment matrix" and "A graphical representation of read partitions").

Columns are numbered from `0`, so column `j` is the source's column `j + 1`.

## Main definitions

* `Domains.Biology.ComputationalBiology.ReadAlignmentMatrix.AlignmentMatrix`: an alignment matrix
  of reads.
* `AlignmentMatrix.active`: the active rows `A_j` of a column.
* `AlignmentMatrix.activeNonterminal`: the active rows `A'_j` of a column that are not terminal.
* `Domains.Biology.ComputationalBiology.ReadAlignmentMatrix.BipartitionsCompatible`: compatibility
  of two bipartitions.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ReadAlignmentMatrix

/-- **Alignment matrix of reads** (Ebler, Haukness, Pesout, Marschall and Paten, *Genome Biology*
20 (2019) 116, Methods). An $m \times n$ matrix $M$ of reads (rows) against variant sites
(columns) with $M_{i,j} \in \Sigma_j \cup \{-\}$, the gap $-$ (here `none`) meaning that read $i$
is uninformative at site $j$; no row or column consists of gaps only. Columns are numbered from
$0$. -/
structure AlignmentMatrix (m n : ℕ) (α : Fin n → Type*) where
  /-- The entry `M i j`: `some a` for a symbol `a ∈ Σ_j`, `none` for a gap. -/
  entry : Fin m → (j : Fin n) → Option (α j)
  /-- No row consists of gaps only. -/
  exists_isSome_row : ∀ i, ∃ j, (entry i j).isSome
  /-- No column consists of gaps only. -/
  exists_isSome_col : ∀ j, ∃ i, (entry i j).isSome

namespace AlignmentMatrix

variable {m n : ℕ} {α : Fin n → Type*} (M : AlignmentMatrix m n α)

/-- **Active rows of a column** (Ebler et al., *Genome Biology* 20 (2019) 116, Methods). Row $i$
is active at column $j$ if its first non-gap entry is at or before $j$ and its last non-gap entry
is at or after $j$: $A_j$ is the set of rows with a non-gap entry at a column $j' \le j$ and one
at a column $j'' \ge j$. Columns are numbered from $0$, and $A_j = \emptyset$ for $j \ge n$. -/
def active (j : ℕ) : Finset (Fin m) :=
  {i | (∃ a : Fin n, (a : ℕ) ≤ j ∧ (M.entry i a).isSome) ∧
    ∃ b : Fin n, j ≤ (b : ℕ) ∧ (M.entry i b).isSome}

/-- **Active non-terminal rows of a column** (Ebler et al., *Genome Biology* 20 (2019) 116,
Methods). Row $i$ is terminal at column $j$ if its last non-gap entry is at $j$, or $j$ is the
last column; $A'_j$ is the set of rows active at $j$ that are not terminal there, which are the
rows with a non-gap entry at a column $j' \le j$ and one at a column $j'' > j$. Columns are
numbered from $0$. -/
def activeNonterminal (j : ℕ) : Finset (Fin m) :=
  {i | (∃ a : Fin n, (a : ℕ) ≤ j ∧ (M.entry i a).isSome) ∧
    ∃ b : Fin n, j < (b : ℕ) ∧ (M.entry i b).isSome}

end AlignmentMatrix

/-- **Compatible bipartitions** (Ebler et al., *Genome Biology* 20 (2019) 116, Methods).
Bipartitions $B = (B^1, B^2)$ and $C = (C^1, C^2)$ are compatible if
$B^1 \cap (C^1 \cup C^2) \subseteq C^1$ and $B^2 \cap (C^1 \cup C^2) \subseteq C^2$. -/
def BipartitionsCompatible {ι : Type*} [DecidableEq ι] (B C : Finset ι × Finset ι) : Prop :=
  B.1 ∩ (C.1 ∪ C.2) ⊆ C.1 ∧ B.2 ∩ (C.1 ∪ C.2) ⊆ C.2

instance {ι : Type*} [DecidableEq ι] (B C : Finset ι × Finset ι) :
    Decidable (BipartitionsCompatible B C) := by
  unfold BipartitionsCompatible
  infer_instance

end Domains.Biology.ComputationalBiology.ReadAlignmentMatrix
