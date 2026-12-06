/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.Omics.ChromosomeConformationMetricFiltering

/-!
# NP-hardness of consistent path filtering

Theorem 1 and Corollary 1 of Duggal et al. for the Consistent-$k$-Paths problem of
`Domains.Biology.Omics.ChromosomeConformationMetricFiltering`: for every function $\kappa$ on the
natural numbers with $\kappa(n) \ge 2$ whenever $n \ge 3$, the problem with $k = \kappa(n)$ on
graphs with $n$ vertices is NP-hard, and it remains NP-hard when every reward is $1$. The constant
functions $\kappa = k$ with $k \ge 2$ and the function $\kappa(n) = n - 1$ (ConsP) qualify.

An optimization problem is NP-hard here through its threshold decision version: given a graph
whose edges carry natural-number lengths and positive natural-number rewards, and a threshold
$\theta$, is there a set of edges of total reward at least $\theta$ whose graph is
$k$-consistent? The number $k$ may depend on the number $n$ of vertices through a function
$\kappa$, so that $\kappa = k$ is Consistent-$k$-Paths and $\kappa(n) = n - 1$ is ConsP; the
decision problems are `consistentPathsDec κ` and, with every reward equal to $1$,
`consistentPathsUnitDec κ`. Instances are decoded from bitstrings with the repository's
canonical `MetaMathlibExt.BitstringEncoding`; undecodable bitstrings, and bitstrings decoding to
malformed instances, are no-instances.

NP-hardness is `Cslib.Complexity.NPHard`: every decision problem in canonical NP has a
polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) to the problem.
Membership in NP is not claimed. The source reduces INDEPENDENT-SET, proved NP-complete in the
repository (`Cslib.Complexity.Karp.indSetDec`), by joining a new vertex to every vertex; the
answer-preserving property of this construction on graphs is proved as
`MathlibExt.Combinatorics.SimpleGraph.PathConsistency.exists_isConsistentEdgeSet_apexJoin_iff`,
while the construction on bitstrings and its polynomial-time computability are not.

## References

* G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford, *Resolving
  spatial inconsistencies in chromosome conformation measurements*, Algorithms for Molecular
  Biology 8 (2013), 8, <https://doi.org/10.1186/1748-7188-8-8>, PMCID PMC3655033: section
  "Problem definition" (Problem 1, Eq. (1), Definitions 1 and 2) and section "NP-Hardness of
  Consistent-k-Paths" (Theorem 1, Corollary 1 and their proofs).
-/

@[expose] public section

namespace WantedExt.Biology.Omics.ChromosomeConformationMetricFilteringWanted

open Domains.Biology.Omics.ChromosomeConformationMetricFiltering

/-- **NP-hardness of Consistent-$k$-Paths** (Duggal et al., Theorem 1). Let $\kappa$ be a function
on the natural numbers with $\kappa(n) \ge 2$ for every $n \ge 3$. Consistent-$\kappa$-Paths takes
a graph on $n$ vertices whose edges $e$ carry a natural-number length $d(e)$ and a positive
natural-number reward $r(e)$, and a natural number $\theta$, and asks whether some set $S$ of
edges has $\sum_{e \in S} r(e) \ge \theta$ and is $\kappa(n)$-consistent: for every $e \in S$,
every path of at most $\kappa(n)$ edges of $S$ joining the ends of $e$ has total length at least
$d(e)$. Then this decision problem over the canonical bitstring encoding of instances
(`consistentPathsDec κ`) is NP-hard (`Cslib.Complexity.NPHard`): every decision problem in NP
has a polynomial-time many-one reduction to it. The constant function $\kappa = k$ for $k \ge 2$
and the function $\kappa(n) = n - 1$ (ConsP) satisfy the hypothesis.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "NP-Hardness of Consistent-k-Paths", Theorem 1 and its
proof (the reduction applies for all $k \ge 2$), with Problem 1 and Definitions 1 and 2 of
section "Problem definition". -/
public theorem_wanted consistentPathsDec_npHard (κ : ℕ → ℕ) (hκ : ∀ n, 3 ≤ n → 2 ≤ κ n) :
    Cslib.Complexity.NPHard (consistentPathsDec κ)

/-- **NP-hardness with unit rewards** (Duggal et al., Corollary 1). Let $\kappa$ be a function on
the natural numbers with $\kappa(n) \ge 2$ for every $n \ge 3$. Consistent-$\kappa$-Paths with
unit rewards takes a graph on $n$ vertices whose edges $e$ carry a natural-number length $d(e)$,
and a natural number $\theta$, and asks whether some set $S$ of at least $\theta$ edges is
$\kappa(n)$-consistent: for every $e \in S$, every path of at most $\kappa(n)$ edges of $S$
joining the ends of $e$ has total length at least $d(e)$. Then this decision problem over the
canonical bitstring encoding of instances (`consistentPathsUnitDec κ`) is NP-hard
(`Cslib.Complexity.NPHard`): every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "NP-Hardness of Consistent-k-Paths", Corollary 1 and its
proof. -/
public theorem_wanted consistentPathsUnitDec_npHard (κ : ℕ → ℕ) (hκ : ∀ n, 3 ≤ n → 2 ≤ κ n) :
    Cslib.Complexity.NPHard (consistentPathsUnitDec κ)

end WantedExt.Biology.Omics.ChromosomeConformationMetricFilteringWanted
