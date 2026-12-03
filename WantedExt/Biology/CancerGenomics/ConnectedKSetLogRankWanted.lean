/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ConnectedKSetLogRank

/-!
# NP-hardness of the max connected k-set log-rank problem

Theorems 1 and 2 of Altieri, Hansen and Vandin on the problems of finding a set of `k` genes,
connected in a gene interaction graph or not, whose mutations are most associated with survival
by the log-rank score `w(S) = V(xˢ) / √(m₁ (m - m₁))` of
`Domains.Biology.CancerGenomics.ConnectedKSetLogRank`:

1. the max `k`-set log-rank problem is NP-hard (`maxKSetLogRank_npHard`);
2. the max connected `k`-set log-rank problem is NP-hard on graphs with at least one vertex of
   degree `O(n^{1/c})`, for a constant `c > 1` (`maxConnectedKSetLogRank_npHard_of_degree_le`);
   it is NP-hard on general graphs (`maxConnectedKSetLogRank_npHard`), as on the complete graph
   it is the max `k`-set problem (`maxConnectedKSetLogRankDec_completeEdges`).

An optimization problem is NP-hard here through its threshold decision version: is there a
feasible set `S` of `k` genes with `w(S) ≥ B`, for a rational threshold `B`? These decision
problems are `maxKSetLogRankDec`, `maxConnectedKSetLogRankDec` and
`maxConnectedKSetLogRankHubDec`.

Encoding: instances are decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

A decision problem `X` is NP-hard when every decision problem `L` in NP
(`MetaMathlibExt.ComplexityTheory.NP`) has a polynomial-time many-one reduction to `X`: a function
`f` from bitstrings to bitstrings, polynomial-time computable with respect to the canonical
bitstring encodings (`MetaMathlibExt.ComplexityTheory.IsPolyTime`), with `L x = X (f x)` for
every bitstring `x`. Membership in NP is not claimed.

## References

* F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated
  subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10
  (2019), 265, <https://doi.org/10.3389/fgene.2019.00265>, PMCID PMC6468148, Section 2.1:
  Theorems 1 and 2, and the remark between them on the complete graph.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted

open MetaMathlibExt.ComplexityTheory Domains.Biology.CancerGenomics.ConnectedKSetLogRank

/-- **The max $k$-set log-rank problem is NP-hard** (Altieri, Hansen and Vandin, Theorem 1).
Given $m$ patients sorted by survival time with censoring indicators $c_j \in \{0, 1\}$, an
$n \times m$ binary mutation matrix $M$ over genes $G$, a size $k$ and a rational threshold $B$,
the problem asks whether some set $S \subseteq G$ of $k$ genes has score

$$w(S) = \frac{V(x^S, c)}{\sqrt{m_1 (m - m_1)}} \ge B,$$

where $x^S_j = 1$ when some gene of $S$ is mutated in patient $j$, $m_1 = \sum_j x^S_j$, $V$ is the
log-rank statistic of Eq. (1), and $w(S) = 0$ when $m_1 = 0$ or $m_1 = m$. This decision problem,
over the canonical bitstring encoding of instances (`maxKSetLogRankDec`), is NP-hard: every
decision problem $L$ in NP has a polynomial-time computable $f$ from bitstrings to bitstrings
with $L(x) = \mathrm{maxKSetLogRankDec}(f(x))$ for every bitstring $x$.

Source: F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated
subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10
(2019) 265 (PMC6468148), Section 2.1, Theorem 1. -/
public theorem_wanted maxKSetLogRank_npHard :
    ∀ L ∈ NP, ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, L x = maxKSetLogRankDec (f x)

/-- **The max connected $k$-set log-rank problem is NP-hard on graphs with a vertex of degree
$O(n^{1/c})$** (Altieri, Hansen and Vandin, Theorem 2). Given $m$ patients sorted by survival
time with censoring indicators $c_j \in \{0, 1\}$, an $n \times m$ binary mutation matrix $M$
over genes $G$, an interaction graph $I$ on $G$, a size $k$ and a rational threshold $B$, the max
connected $k$-set log-rank problem asks whether some set $S \subseteq G$ of $k$ genes whose
induced subgraph $I[S]$ is connected has score

$$w(S) = \frac{V(x^S, c)}{\sqrt{m_1 (m - m_1)}} \ge B,$$

with $x^S$, $m_1$ and the log-rank statistic $V$ as for the max $k$-set problem, and $w(S) = 0$
when $m_1 = 0$ or $m_1 = m$. Let $\gamma > 1$ (the source's constant $c$, renamed to keep it
apart from the censoring vector). Then there is a constant $C > 0$ such that the problem
restricted to instances whose interaction graph, on $n$ genes, has at least one vertex of degree
at most $C n^{1/\gamma}$ (`maxConnectedKSetLogRankHubDec γ C`, which rejects every other
bitstring) is NP-hard: every decision problem $L$ in NP has a polynomial-time computable $f$ from
bitstrings to bitstrings with $L(x) = \mathrm{maxConnectedKSetLogRankHubDec}_{\gamma, C}(f(x))$
for every bitstring $x$.

Source: F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated
subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10
(2019) 265 (PMC6468148), Section 2.1, Theorem 2. -/
public theorem_wanted maxConnectedKSetLogRank_npHard_of_degree_le (γ : ℝ) (hγ : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L ∈ NP, ∃ f : List Bool → List Bool, IsPolyTime f ∧
      ∀ x, L x = maxConnectedKSetLogRankHubDec γ C (f x)

/-- **The max connected $k$-set log-rank problem is NP-hard on general graphs** (Altieri, Hansen
and Vandin, Section 2.1). Given $m$ patients sorted by survival time with censoring indicators
$c_j \in \{0, 1\}$, an $n \times m$ binary mutation matrix $M$ over genes $G$, an arbitrary
interaction graph $I$ on $G$, a size $k$ and a rational threshold $B$, the problem asks whether
some set $S \subseteq G$ of $k$ genes whose induced subgraph $I[S]$ is connected has score
$w(S) \ge B$, with $w(S) = 0$ when $m_1 = 0$ or $m_1 = m$. This decision problem, over the
canonical bitstring encoding of instances (`maxConnectedKSetLogRankDec`), is NP-hard: every
decision problem $L$ in NP has a polynomial-time computable $f$ from bitstrings to bitstrings
with $L(x) = \mathrm{maxConnectedKSetLogRankDec}(f(x))$ for every bitstring $x$. When $I$ is
complete and $k \ge 1$ the problem is the max $k$-set log-rank problem
(`maxConnectedKSetLogRankDec_completeEdges`), which is NP-hard by Theorem 1.

Source: F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated
subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10
(2019) 265 (PMC6468148), Section 2.1, the remark after the definition of the max connected
$k$-set log-rank problem. -/
public theorem_wanted maxConnectedKSetLogRank_npHard :
    ∀ L ∈ NP, ∃ f : List Bool → List Bool, IsPolyTime f ∧
      ∀ x, L x = maxConnectedKSetLogRankDec (f x)

end WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted
