/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits

/-! # k-Dollo completions and phylogeny matrices

The existing `Cslib.Bioinformatics.Phylogenetics.Splits.IsPerfectPhylogeny` and
`Cslib.Bioinformatics.Phylogenetics.Splits.compatible_iff_not_fourGametes` concern
unrooted splits. Here the root is specified and has the all-zero mutation vector.
-/

@[expose] public section

namespace WantedExt.Biology.KDolloCompletionWanted

/-- Edges oriented away from the root. -/
noncomputable def childEdges {v : ℕ} (G : SimpleGraph (Fin v)) (root : Fin v) :
    Finset (Fin v × Fin v) := by
  classical
  exact Finset.univ.filter fun e =>
    G.Adj e.1 e.2 ∧ G.dist root e.2 = G.dist root e.1 + 1

/-- A finite rooted tree with exactly the rows as its terminal leaves, an all-zero root,
and at most one gain and `k` losses of each mutation. Unary vertices and repeated row vectors
are allowed; distinct rows label distinct leaves. -/
def IsKDolloPhylogenyMatrix {n m : ℕ} (k : ℕ) (A : Fin n → Fin m → Bool) : Prop :=
  ∃ (v : ℕ) (G : SimpleGraph (Fin v)) (root : Fin v)
    (label : Fin v → Fin m → Bool) (leaf : Fin n → Fin v),
    G.IsTree ∧ Function.Injective leaf ∧
      (∀ u, (∀ w, (u, w) ∉ childEdges G root) ↔ ∃ i, leaf i = u) ∧
      (∀ j, label root j = false) ∧ (∀ i j, label (leaf i) j = A i j) ∧
      ∀ j,
        ((childEdges G root).filter fun e =>
          label e.1 j = false ∧ label e.2 j = true).card ≤ 1 ∧
        ((childEdges G root).filter fun e =>
          label e.1 j = true ∧ label e.2 j = false).card ≤ k

/-- Completion states lie in `0, …, k + 1`. State `1` records presence; `0` records ancestral
absence and state `s ≥ 2` records loss number `s - 1`. -/
def IsKCompletion {n m : ℕ} (k : ℕ) (A : Fin n → Fin m → Bool)
    (B : Fin n → Fin m → Fin (k + 2)) : Prop :=
  ∀ i j, ((B i j).val = 1 ↔ A i j = true) ∧
    ((B i j).val = 0 ∨ 2 ≤ (B i j).val ↔ A i j = false)

/-- A `3 × 2` array of states in `{0, …, k + 1}`, read row by row as `(a, b), (c, d), (e, f)`,
is forbidden when it has one of the forms `(i₁ 0; 0 j₁; i₁' j₁')`, `(i₁ j₁''; 0 j₂; i₁' j₂)`,
`(i₂ 0; i₁'' j₁; i₂ j₁')` or `(i₂ j₁''; i₁'' j₂; i₂ j₂)`, where `i₁, i₁', j₁, j₁' ∈ {1, …, k + 1}`,
`i₂, j₂ ∈ {2, …, k + 1}`, `i₁'' ∈ {1, …, k + 1} \ {i₂}` and `j₁'' ∈ {1, …, k + 1} \ {j₂}`. -/
def ForbiddenPattern {k : ℕ} (a b c d e f : Fin (k + 2)) : Prop :=
  (1 ≤ a.val ∧ b.val = 0 ∧ c.val = 0 ∧ 1 ≤ d.val ∧ 1 ≤ e.val ∧ 1 ≤ f.val) ∨
  (1 ≤ a.val ∧ 1 ≤ b.val ∧ b ≠ d ∧ c.val = 0 ∧ 2 ≤ d.val ∧ 1 ≤ e.val ∧ f = d) ∨
  (2 ≤ a.val ∧ b.val = 0 ∧ 1 ≤ c.val ∧ c ≠ a ∧ 1 ≤ d.val ∧ e = a ∧ 1 ≤ f.val) ∨
  (2 ≤ a.val ∧ 1 ≤ b.val ∧ b ≠ d ∧ 1 ≤ c.val ∧ c ≠ a ∧ 2 ≤ d.val ∧ e = a ∧ f = d)

/-- A completion avoiding every forbidden pattern in any ordering of three distinct rows
and two distinct columns. -/
def IsKDolloCompletion {n m : ℕ} (k : ℕ) (A : Fin n → Fin m → Bool)
    (B : Fin n → Fin m → Fin (k + 2)) : Prop :=
  IsKCompletion k A B ∧
    ∀ (rows : Fin 3 → Fin n) (cols : Fin 2 → Fin m),
      Function.Injective rows → Function.Injective cols →
        ¬ ForbiddenPattern (B (rows 0) (cols 0)) (B (rows 0) (cols 1))
          (B (rows 1) (cols 0)) (B (rows 1) (cols 1))
          (B (rows 2) (cols 0)) (B (rows 2) (cols 1))

/-- A binary cell-by-mutation matrix, with `0 < n`, admits a `k`-Dollo phylogeny if and only
if it has a `k`-Dollo completion. The row set is nonempty, as a finite rooted tree has a
terminal leaf. The phylogeny has an all-zero root, at most one gain per mutation and at most
`k` losses; the completion avoids precisely the four forbidden three-row, two-column patterns.

Sources: P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael,
"ConDoR: tumor phylogeny inference with a copy-number constrained mutation loss model",
Genome Biology 24 (2023), Methods, Definitions 2–3 and Theorem 1,
https://doi.org/10.1186/s13059-023-03106-5; M. El-Kebir,
"SPhyR: tumor phylogeny estimation from single-cell sequencing data under loss and error",
Bioinformatics 34 (2018), i671–i679, https://doi.org/10.1093/bioinformatics/bty589. -/
public theorem_wanted isKDolloPhylogenyMatrix_iff_exists_completion
    (n m k : ℕ) (A : Fin n → Fin m → Bool) (hn : 0 < n) :
    IsKDolloPhylogenyMatrix k A ↔
      ∃ B : Fin n → Fin m → Fin (k + 2), IsKDolloCompletion k A B

end WantedExt.Biology.KDolloCompletionWanted
