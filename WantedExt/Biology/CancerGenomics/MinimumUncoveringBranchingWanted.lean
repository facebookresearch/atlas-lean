/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.Order.Dilworth
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Minimum uncovering branching

The containment digraph uses distinct column supports as vertices and **all** proper inclusions
as arcs. A branching has out-degree at most one; a linear branching also has in-degree at most
one. Its cost is the number of pairs `(r, v)` for which `r` belongs to `v` but to no selected
in-neighbor of `v`.

The row-split correspondence counts **all** output rows, not the increase in the row count.
It allows an empty split fiber for an all-zero input row, as in the construction of the source.
Conflict-freeness is the rooted, irreversible mutation criterion: supports must be nested or
disjoint. For example, columns displaying `11`, `10`, and `01` conflict even if `00` is absent.
This differs from the unrooted four-gamete test on the same rows.

The computational clauses use polynomial-time computability on a dense encoding in the
repository's multi-stack Turing-machine model. They do not assert the sharper step counts
from the paper in that model. Theorem 2.1 quotes an almost-linear arc bound on the weighted
containment graph once it has been built, not on reading the matrix. An explicit graph input
also includes its vertices, even when there are no arcs. Theorems 4.2 and 4.8 give the respective
matrix-level bounds `O(n² (m + n^{o(1)}))` and
`O(n^{w(w+1)} (w⁴ + n^{2+o(1)}) + n²m)` in the source's algorithmic analysis.
The height-two APX-hardness and fixed-height approximation results (Hujdurović et al.,
Theorems 4.1 and 4.11) concern a different restriction and are not part of the Lean statement.

## References

* N. Baghirova, E. Galby and M. Milanič, *Perfect phylogenies via the Minimum Uncovering
  Branching problem: efficiently solvable cases*, IEEE TCBB 22(5) (2025), 2043–2056,
  [arXiv:2506.18578](https://arxiv.org/abs/2506.18578), Theorems 2.1, 4.2 and 4.8,
  Observations 2.2 and 2.3, and Corollaries 3.3 and 3.5.
* A. Hujdurović, E. Husić, M. Milanič, R. Rizzi and A. I. Tomescu, *Perfect phylogenies via
  branchings in acyclic digraphs and a generalization of Dilworth's theorem*, ACM TALG 14(2)
  (2018), [arXiv:1701.05492](https://arxiv.org/abs/1701.05492), Definition 1.2 and Theorem 2.1.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.MinimumUncoveringBranching

open Cslib.Bioinformatics.Phylogenetics.Splits (charSplit)
open Cslib.Complexity (IsPolyTime)
open MathlibExt.Combinatorics.Order.DilworthWanted (maxAntichainSize)

variable {m n : ℕ}

/-- The distinct supports of the columns of a binary matrix, including the empty support if a
column is all zero. -/
def supports (M : Fin m → Fin n → Bool) : Finset (Finset (Fin m)) :=
  Finset.univ.image fun j ↦ charSplit (M · j)

/-- A finite set of directed pairs of row supports. -/
abbrev Arcs (m : ℕ) := Finset (Finset (Fin m) × Finset (Fin m))

/-- The arcs of the containment digraph, directed from smaller to larger support. This is not
its transitive reduction. -/
def containmentArcs (M : Fin m → Fin n → Bool) : Arcs m :=
  ((supports M).product (supports M)).filter fun e ↦ e.1 ⊂ e.2

/-- A branching selects containment arcs and at most one outgoing arc per vertex. -/
def IsBranching (M : Fin m → Fin n → Bool) (B : Arcs m) : Prop :=
  B ⊆ containmentArcs M ∧ ∀ ⦃u v v'⦄, (u, v) ∈ B → (u, v') ∈ B → v = v'

/-- The additional in-degree condition for a branching to be linear. -/
def HasAtMostOneIncoming (B : Arcs m) : Prop :=
  ∀ ⦃u u' v⦄, (u, v) ∈ B → (u', v) ∈ B → u = u'

/-- The pairs `(r, v)` with `r ∈ v` not covered by a selected incoming arc to `v`. -/
noncomputable def uncoveredPairs (M : Fin m → Fin n → Bool) (B : Arcs m) :
    Finset (Fin m × Finset (Fin m)) := by
  classical
  exact (Finset.univ.product (supports M)).filter fun (r, v) ↦
    r ∈ v ∧ ¬ ∃u, (u, v) ∈ B ∧ r ∈ u

open Classical in
/-- The minimum number of uncovered pairs among all branchings; the empty branching is feasible. -/
noncomputable def uncoveringNumber (M : Fin m → Fin n → Bool) : ℕ :=
  Nat.find (show ∃ k, ∃ B : Arcs m, IsBranching M B ∧ (uncoveredPairs M B).card = k from
    ⟨_, ∅, ⟨Finset.empty_subset _, by simp⟩, rfl⟩)

open Classical in
/-- The minimum number of uncovered pairs among the linear branchings. -/
noncomputable def linearUncoveringNumber (M : Fin m → Fin n → Bool) : ℕ :=
  Nat.find (show ∃ k, ∃ B : Arcs m,
    IsBranching M B ∧ HasAtMostOneIncoming B ∧ (uncoveredPairs M B).card = k from
    ⟨_, ∅, ⟨Finset.empty_subset _, by simp⟩, by simp [HasAtMostOneIncoming], rfl⟩)

/-- The width of a finite family of supports, ordered by inclusion. -/
noncomputable def width (S : Finset (Finset (Fin m))) : ℕ :=
  maxAntichainSize {v // v ∈ S}

/-- The sum of the widths of the induced subposets of supports containing each row. -/
noncomputable def rowWidthSum (M : Fin m → Fin n → Bool) : ℕ :=
  ∑ r : Fin m, width ((supports M).filter (r ∈ ·))

/-- The largest sum of support cardinalities over an antichain of the containment digraph. -/
noncomputable def maxAntichainWeight (M : Fin m → Fin n → Bool) : ℕ := by
  classical
  exact (supports M).powerset.sup fun A ↦
    if IsAntichain (· ≤ ·) (A : Set (Finset (Fin m))) then ∑ v ∈ A, v.card else 0

/-- The maximal supports of the matrix, i.e. the sinks of the containment digraph. -/
noncomputable def maximalSupports (M : Fin m → Fin n → Bool) : Finset (Finset (Fin m)) := by
  classical
  exact (supports M).filter fun u ↦ ¬ ∃v ∈ supports M, u ⊂ v

/-- A partition of the supports into nonempty inclusion chains. -/
def IsChainPartition (S : Finset (Finset (Fin m)))
    (P : Finset (Finset (Finset (Fin m)))) : Prop :=
  (∀ C ∈ P, C.Nonempty ∧ C ⊆ S ∧ IsChain (· ≤ ·) (C : Set (Finset (Fin m)))) ∧
  ∀ u ∈ S, ∃! C, C ∈ P ∧ u ∈ C

/-- Join consecutive supports in each chain of a partition, in increasing inclusion order. -/
noncomputable def consecutiveArcs (S : Finset (Finset (Fin m)))
    (P : Finset (Finset (Finset (Fin m)))) : Arcs m := by
  classical
  exact (S.product S).filter fun (u, v) ↦ u ⊂ v ∧
    ∃ C ∈ P, u ∈ C ∧ v ∈ C ∧ ¬ ∃w ∈ C, u ⊂ w ∧ w ⊂ v

/-- `N` is a conflict-free row split of `M` if its rows can be assigned to the rows of `M` so
that each input row is the bitwise OR of its fiber and the column supports of `N` are nested or
disjoint. The empty OR is zero. -/
def IsConflictFreeRowSplit {s : ℕ} (M : Fin m → Fin n → Bool)
    (N : Fin s → Fin n → Bool) : Prop :=
  (∃ origin : Fin s → Fin m, ∀ r j, M r j = true ↔ ∃i, origin i = r ∧ N i j = true) ∧
  ∀ i j, let A := charSplit (N · i); let B := charSplit (N · j)
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- A dense binary matrix input consists of a column count and a list of bit rows. -/
abbrev DenseInput := ℕ × List (List Bool)

/-- Every row of a well-formed dense input has the declared length. -/
def DenseInput.WellFormed (x : DenseInput) : Prop :=
  ∀ row ∈ x.2, row.length = x.1

/-- Read the entries of a dense input. The default is never used on a well-formed input. -/
def DenseInput.matrix (x : DenseInput) : Fin x.2.length → Fin x.1 → Bool :=
  fun i j ↦ (x.2.get i).getD j.val false

/-- Decode a branching certificate given by pairs of column indices (representatives of
supports). An out-of-range index rejects the whole certificate. -/
def DenseInput.decodeArcs (x : DenseInput) (out : List (ℕ × ℕ)) : Option (Arcs x.2.length) := do
  let es ← out.mapM fun (i, j) ↦ do
    if hi : i < x.1 then
      if hj : j < x.1 then
        some (charSplit (x.matrix · ⟨i, hi⟩), charSplit (x.matrix · ⟨j, hj⟩))
      else none
    else none
  return es.toFinset

/-- **Minimum uncovering branching: correspondence, bounds and fixed-width tractability.**
A linear branching is the consecutive-arc set of a unique chain partition, and every chain
partition gives a linear branching. A branching gives a conflict-free row split with exactly
its number of uncovered pairs; a conflict-free split gives a branching with cost at most its
row count. Thus the minimum total split-row count is the uncovering number.

The maximum support-cardinality antichain weight is at most the sum of row widths, at most the
minimum branching cost, at most the minimum linear branching cost. When there are as many
maximal supports as the width, these bounds all agree. On dense inputs the antichain weight is
polynomial-time computable, an optimal branching can be found in polynomial time on the
maximal-support promise, and for each fixed width cap the minimum cost is computable in
polynomial time on inputs satisfying the cap. The algorithms must be correct on all well-formed
inputs within their respective promises. -/
public theorem_wanted minimumUncoveringBranching_bounds_and_boundedWidth :
    (∀ {m n : ℕ} (M : Fin m → Fin n → Bool) (B : Arcs m),
      IsBranching M B ∧ HasAtMostOneIncoming B ↔
        ∃! P, IsChainPartition (supports M) P ∧ consecutiveArcs (supports M) P = B) ∧
    (∀ {m n : ℕ} (M : Fin m → Fin n → Bool) (B : Arcs m), IsBranching M B →
      ∃ N : Fin (uncoveredPairs M B).card → Fin n → Bool, IsConflictFreeRowSplit M N) ∧
    (∀ {m n s : ℕ} (M : Fin m → Fin n → Bool) (N : Fin s → Fin n → Bool),
      IsConflictFreeRowSplit M N → ∃ B, IsBranching M B ∧ (uncoveredPairs M B).card ≤ s) ∧
    (∀ {m n : ℕ} (M : Fin m → Fin n → Bool),
      maxAntichainWeight M ≤ rowWidthSum M ∧ rowWidthSum M ≤ uncoveringNumber M ∧
        uncoveringNumber M ≤ linearUncoveringNumber M) ∧
    (∀ {m n : ℕ} (M : Fin m → Fin n → Bool), (maximalSupports M).card = width (supports M) →
      maxAntichainWeight M = rowWidthSum M ∧ rowWidthSum M = uncoveringNumber M ∧
        uncoveringNumber M = linearUncoveringNumber M) ∧
    (∃ solve : DenseInput → ℕ, IsPolyTime solve ∧
      ∀ x, x.WellFormed → solve x = maxAntichainWeight x.matrix) ∧
    (∃ solve : DenseInput → List (ℕ × ℕ), IsPolyTime solve ∧
      ∀ x : DenseInput, x.WellFormed → (maximalSupports x.matrix).card = width (supports x.matrix) →
        ∃ B, x.decodeArcs (solve x) = some B ∧ IsBranching x.matrix B ∧
          (uncoveredPairs x.matrix B).card = uncoveringNumber x.matrix) ∧
    (∀ k : ℕ, ∃ solve : DenseInput → ℕ, IsPolyTime solve ∧
      ∀ x, x.WellFormed → width (supports x.matrix) ≤ k → solve x = uncoveringNumber x.matrix)

end WantedExt.Biology.CancerGenomics.MinimumUncoveringBranching
