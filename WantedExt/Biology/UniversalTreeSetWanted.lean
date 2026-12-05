/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat

/-! # Minimal size of a universal tree set

A *split* of a taxon set `X` with `|X| = n` is a bipartition `A | B` into nonempty
parts, stored here by one side `A : Finset (Fin n)` with both `A` and `Aᶜ` nonempty. A
phylogenetic `X`-tree *displays* a split when deleting some edge produces it; here a tree
is an unrooted binary phylogenetic tree (`UnrootedBinaryTree`) and it displays `A` when
either side `A` or `Aᶜ` is one of its edge splits (`edgeSplits`), so display does not
depend on which side of each edge `edgeSplits` stores. By the splits-equivalence theorem
(`splits_equivalence`: a family of splits is displayed by one binary tree exactly when
its members are pairwise `Compatible`), the minimum below is unchanged by restricting to
binary trees.

A *universal tree set* is a collection of `X`-trees that together display every split of
`X`, and the *universal incompatibility* `U(n)` is the minimum size of such a collection
(`universalIncompatibility`). For `n = 2` or `n ≥ 4`, writing `n = 2 * m` or
`n = 2 * m + 1`, `U(n) = ⌈(1 / 2) * C(n, m)⌉`; for `n = 3` every split is trivial and
the star tree displays all of them, so `U(3) = 1` (the formula would give `2`). The
*normalized incompatibility* of a split system `S` (`normalizedIncompatibility`), the
least number of trees displaying `S` (at least one, following the source's convention
that a tree set has size `k ≥ 1`) divided by `U(|X|)`, lies in `(0, 1]` for split
systems whose members have both sides nonempty, the empty system included, and compares
split networks built on different numbers of taxa.

Sources: M. Hendriksen and N. Kapust, "On the comparison of incompatibility of split
systems across different numbers of taxa", arXiv:2004.00062 (2020),
https://doi.org/10.48550/arXiv.2004.00062, Theorem 2.1 (splits equivalence, quoted),
Theorems 3.1–3.2 and Corollary 3.1 (combinatorial tools), Theorem 4.1 (main theorem,
corrected for `n = 3` by the remark after Lemma 3.2) and Theorem 4.2 (Sperner, quoted).
-/

@[expose] public section

namespace WantedExt.Biology.UniversalTreeSetWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

/-- A family of `k` unrooted binary phylogenetic trees on `n` taxa is a **universal tree
set** when every split of the taxon set — every `A` with both sides `A` and `Aᶜ`
nonempty — is displayed by some tree, that is, when either side `A` or `Aᶜ` lies in its
edge splits. Quantifying up to complement makes display correct whichever side of each
edge `edgeSplits` stores; the library in fact stores both sides of every edge (see the
`edgeSplits` documentation, `compl_edgeSide` and `splitSet_eq_edgeSplits`). -/
def IsUniversalTreeSet (n k : ℕ) (trees : Fin k → UnrootedBinaryTree (Fin n)) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → Aᶜ.Nonempty →
    ∃ i, A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i)

/-- The **universal incompatibility** `U(n)`: the minimum size of a universal tree set on
`n` taxa. -/
noncomputable def universalIncompatibility (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin n), IsUniversalTreeSet n k trees}

/-- The least number of trees needed to display every split of a split system `S`,
counted up to complement as in `IsUniversalTreeSet`. Following the source, a tree set
has size `k ≥ 1`, so the minimum is over `1 ≤ k`; in particular the empty split system
needs one tree, not zero. -/
noncomputable def minTreesForSplitSystem (n : ℕ) (S : Finset (Finset (Fin n))) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∃ trees : Fin k → UnrootedBinaryTree (Fin n),
    ∀ A ∈ S, ∃ i, A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i)}

/-- The **normalized incompatibility** of a split system `S` on `n` taxa: the least number
of trees displaying `S` divided by `U(n)`. The source notes it lies in `(0, 1]` for
split systems whose members have both sides nonempty on `n ≥ 2` taxa, the empty system
included, comparing split networks across different numbers of taxa.

Source: Hendriksen and Kapust (2020), normalized incompatibility. -/
noncomputable def normalizedIncompatibility (n : ℕ) (S : Finset (Finset (Fin n))) : ℝ :=
  (minTreesForSplitSystem n S : ℝ) / (universalIncompatibility n : ℝ)

/-- **Minimal size of a universal tree set** (Hendriksen and Kapust 2020, Theorem 4.1):
for `n = 2` or `n ≥ 4`, writing `n = 2 * m` or `n = 2 * m + 1`, the universal
incompatibility is `U(n) = ⌈(1 / 2) * C(n, m)⌉`. For `n = 3` every split is trivial and
the star tree displays all of them, so `U(3) = 1` (the formula would give `2`); this
corrects the printed Theorem 4.1, which states the formula for every `n ≥ 2`, by the
source's own remark after Lemma 3.2. The `n = 2` case uses the two-leaf single-edge
tree in `UnrootedBinaryTree (Fin 2)`: both vertices have degree one
(`SimpleGraph.complete_graph_degree`) and the single edge is a tree
(`SimpleGraph.isTree_iff_connected_and_card` with `SimpleGraph.connected_top`), whose
edge splits display `{0}`. Finally, the normalized incompatibility of a split system
whose members have both sides nonempty lies in `(0, 1]` on `n ≥ 2` taxa, the empty
system included.

Source: Hendriksen and Kapust (2020), Theorem 4.1 and the remark after Lemma 3.2, and
normalized incompatibility. -/
public theorem_wanted universalIncompatibility_eq :
    (∀ n m : ℕ, (n = 2 ∨ 4 ≤ n) → (n = 2 * m ∨ n = 2 * m + 1) →
      universalIncompatibility n = ⌈(n.choose m : ℝ) / 2⌉₊)
      ∧ universalIncompatibility 3 = 1
      ∧ ∀ n : ℕ, ∀ S : Finset (Finset (Fin n)), 2 ≤ n →
        (∀ A ∈ S, A.Nonempty ∧ Aᶜ.Nonempty) →
        0 < normalizedIncompatibility n S ∧ normalizedIncompatibility n S ≤ 1

end WantedExt.Biology.UniversalTreeSetWanted
