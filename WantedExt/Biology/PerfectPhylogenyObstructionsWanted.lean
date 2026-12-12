/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # No bounded-size obstructions for eight-state perfect phylogeny -/

@[expose] public section

namespace WantedExt.Biology.PerfectPhylogenyObstructionsWanted

/-- For a natural number $m$, a character on the taxa $\{0, \dots, m - 1\}$ is a partition of
that set into nonempty parts, its states, with no names attached to them; for $m = 0$ the only
character is the empty partition. Source: L. van Iersel, M. Jones and S. Kelk, Systematic
Biology 68(5) (2019), 814–827, Mathematical Definitions. -/
abbrev Character (m : ℕ) := Finpartition (Finset.univ : Finset (Fin m))

/-- A finite collection $C$ of characters on the taxa $\{0, \dots, m - 1\}$ has state bound $r$
when every character in $C$ has at most $r$ parts, an $r$-state character in the sense of the
source's Mathematical Definitions. -/
def HasStateBound {m : ℕ} (r : ℕ) (C : Finset (Character m)) : Prop :=
  ∀ χ ∈ C, χ.parts.card ≤ r

/-- A simple graph $T$ on the vertices $\{0, \dots, v - 1\}$, with an injective labelling $\ell$
of the taxa $\{0, \dots, m - 1\}$ by vertices, displays a character $\chi$ when every vertex can
be assigned to a part of $\chi$ so that, for each part $S$, the vertices assigned to $S$ induce a
connected subgraph of $T$, and $\ell(x)$ is assigned to $S$ exactly when $x \in S$. $T$ need not
be a tree. This is the vertex-partition form of display in the source's Mathematical
Definitions. -/
def Displays {m v : ℕ} (T : SimpleGraph (Fin v)) (label : Fin m ↪ Fin v)
    (χ : Character m) : Prop :=
  ∃ state : Fin v → χ.parts, ∀ S : χ.parts,
    (T.induce {w | state w = S}).Connected ∧
      ∀ x : Fin m, state (label x) = S ↔ x ∈ S.val

/-- A finite collection $C$ of characters on the taxa $\{0, \dots, m - 1\}$ is compatible when,
for some $v$, a tree $T$ on the vertices $\{0, \dots, v - 1\}$ and an injective labelling $\ell$
of the taxa, whose image is exactly the set of vertices of degree at most one, are such that $T$
displays every character of $C$ under $\ell$. Vertices of degree two are allowed. With no taxa
($m = 0$) no tree qualifies, so no collection on zero taxa is compatible, not even the empty
one. Source: the source's Mathematical Definitions. -/
def Compatible {m : ℕ} (C : Finset (Character m)) : Prop :=
  ∃ v : ℕ, ∃ T : SimpleGraph (Fin v), ∃ label : Fin m ↪ Fin v,
    T.IsTree ∧
      (∀ w : Fin v, (T.neighborSet w).ncard ≤ 1 ↔ ∃ x : Fin m, label x = w) ∧
      ∀ χ ∈ C, Displays T label χ

/-- For natural numbers $r$ and $t$: for every $m$ and every finite collection $C$ of characters
on the taxa $\{0, \dots, m - 1\}$, each with at most $r$ parts, $C$ is compatible if and only if
every subcollection of $C$ with at most $t$ characters is compatible; $t$ is then a value of
$f(r)$ in the source's Conjecture 1.1. -/
def LocalObstructionBound (r t : ℕ) : Prop :=
  ∀ m : ℕ, ∀ C : Finset (Character m), HasStateBound r C →
    (Compatible C ↔ ∀ D ⊆ C, D.card ≤ t → Compatible D)

/-- For every integer `t`, there is an incompatible collection of eight-state characters
all of whose subcollections of size at most `t` are compatible. Concretely, for every even
`n ≥ 4`, there is a collection on `2 * n` taxa with exactly `2 * n - 4` characters that is
incompatible, but deleting any single character leaves a compatible collection.
Consequently there is no uniform local-obstruction bound for eight-state characters,
nor for characters with at most `r` states for any `r ≥ 8`.

Taxa are enumerated by `Fin m`, so arbitrary finite sets are represented up to relabelling.
Characters are actual partitions, independent of state names. The integer comparison of
subcollection cardinalities also covers negative `t`, for which the local condition is vacuous.
Display uses the source's equivalent connected-vertex-class formulation.

Source: L. van Iersel, M. Jones and S. Kelk, "A third strike against perfect phylogeny",
Systematic Biology 68(5) (2019), 814–827, https://doi.org/10.1093/sysbio/syz009:
Conjecture 1.1, Definition 2.4 with Lemmas A.22 and A.29 (n = 4 in "Example for Eight
Taxa"), Theorem A.30; arXiv:1804.07232v2 (2019), Conjecture 1, Definition 4, Lemmas 22
and 29, Theorem 30, https://doi.org/10.48550/arXiv.1804.07232. -/
public theorem_wanted no_bounded_size_obstructions :
    (∀ t : ℤ, ∃ m : ℕ, ∃ C : Finset (Character m),
      HasStateBound 8 C ∧ ¬ Compatible C ∧
        ∀ D ⊆ C, (D.card : ℤ) ≤ t → Compatible D) ∧
    (∀ n : ℕ, Even n → 4 ≤ n → ∃ C : Finset (Character (2 * n)),
      C.card = 2 * n - 4 ∧ HasStateBound 8 C ∧ ¬ Compatible C ∧
        ∀ χ ∈ C, Compatible (C.erase χ)) ∧
    (¬ ∃ t : ℕ, LocalObstructionBound 8 t) ∧
    (∀ r : ℕ, 8 ≤ r → ¬ ∃ t : ℕ, LocalObstructionBound r t)

end WantedExt.Biology.PerfectPhylogenyObstructionsWanted
