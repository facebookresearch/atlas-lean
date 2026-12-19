/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.SafeConjunctiveQueries
public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition

/-!
# Treewidth of a conjunctive query

The Gaifman graph of a conjunctive query, its treewidth, and the class `TW(k)` of
conjunctive queries of treewidth at most `k`.

## References

* M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
  Data*, preliminary version of 19 August 2022, the definition of the Gaifman graph of a
  conjunctive query (pp. 179–180) and Definition 21.9 (p. 180),
  <https://github.com/pdm-book/community>.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The vertices of the Gaifman graph of `Q`: the variables occurring in some body atom
(`Q.bodyVars`) that do not occur in the head (`Q.headVars`). Constants contribute no
vertices. -/
def gaifmanVerts (Q : Query) : Type :=
  {v : ℕ // v ∈ Q.bodyVars ∧ v ∉ Q.headVars}

/-- The Gaifman graph of `Q`: the undirected graph on `gaifmanVerts Q` with an edge between
two distinct vertices when they occur together in some body atom. `SimpleGraph.fromRel`
symmetrizes the co-occurrence relation and drops the loops, so `(gaifmanGraph Q).Adj u v`
holds exactly when `u ≠ v` and `Term.var u.val` and `Term.var v.val` both occur in `a.2`
for some `a ∈ Q.body` (`SimpleGraph.fromRel_adj`). -/
def gaifmanGraph (Q : Query) : SimpleGraph (gaifmanVerts Q) :=
  SimpleGraph.fromRel fun (u v : gaifmanVerts Q) =>
    ∃ a ∈ Q.body, Term.var u.val ∈ a.2 ∧ Term.var v.val ∈ a.2

/-- The class `TW(k)` of conjunctive queries of treewidth at most `k`, for `1 ≤ k`: the
queries whose Gaifman graph has treewidth at most `k`. Membership is characterized by
`treewidth`: `Q ∈ TW k hk ↔ (treewidth Q).val ≤ (k : ℤ)`. -/
def TW (k : ℕ) (_hk : 1 ≤ k) : Set Query :=
  {Q | (gaifmanGraph Q).HasTreewidthAtMost k}

/-- **Treewidth of a conjunctive query.** For a conjunctive query `Q`, `treewidth Q` is the
treewidth of its Gaifman graph `gaifmanGraph Q`, as an integer: `-1` when the Gaifman graph
has no vertices, and otherwise the least `n : ℕ` such that the Gaifman graph has treewidth
at most `n`. The Gaifman graph has as vertices the variables occurring in the body but not
in the head of `Q`, with an edge between two distinct vertices when they occur together in
some body atom. For `1 ≤ k`, `Q ∈ TW k hk` holds exactly when `treewidth Q ≤ k`.

The empty Gaifman graph occurs for ordinary safe queries, for example
`Answer(x) :- R(x)`; its treewidth is `-1` under the standard convention, matching
`SimpleGraph.HasTreewidthAtMost` of the empty graph for every bound.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory:
Querying Data*, preliminary version of 19 August 2022, the definition of the Gaifman graph of
a conjunctive query (pp. 179–180) and Definition 21.9 (p. 180),
<https://github.com/pdm-book/community>. -/
def_wanted treewidth (Q : Query) : {t : ℤ //
  (IsEmpty (gaifmanVerts Q) → t = -1) ∧
  (Nonempty (gaifmanVerts Q) →
    ∃ n : ℕ, t = (n : ℤ) ∧ (gaifmanGraph Q).HasTreewidthAtMost n ∧
      ∀ m, (gaifmanGraph Q).HasTreewidthAtMost m → n ≤ m) ∧
  ∀ (k : ℕ) (hk : 1 ≤ k), Q ∈ TW k hk ↔ t ≤ (k : ℤ)}

end Cslib.Databases.ConjunctiveQueries.WithConstants
