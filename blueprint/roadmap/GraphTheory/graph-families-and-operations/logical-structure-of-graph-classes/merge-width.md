# Merge-width

Merge-width measures how well a graph can be built by merging parts of a partition while recording, for each pair of parts, a default adjacency and the exceptional pairs; it unifies tree-width, degeneracy, twin-width, clique-width and the generalized colouring numbers.

For a set $V$ write $\binom{V}{2}$ for its two-element subsets and, for $A, B \subseteq V$, $AB = \{ab : a \in A, b \in B, a \ne b\}$. A *merge sequence* of a graph $G = (V, E)$ is a sequence $(\mathcal{P}_1, R_1), \dots, (\mathcal{P}_m, R_m)$ such that

1. $\mathcal{P}_1, \dots, \mathcal{P}_m$ are partitions of $V$, $\mathcal{P}_1$ is the partition into singletons, $\mathcal{P}_m$ has a single part, and each $\mathcal{P}_t$ is coarser than or equal to $\mathcal{P}_{t-1}$;
2. $R_1 \subseteq \dots \subseteq R_m \subseteq \binom{V}{2}$; the pairs in $R_t$ are *resolved* at time $t$;
3. for every $t$ and all parts $A, B \in \mathcal{P}_t$, either $AB \setminus R_t \subseteq E$ or $AB \setminus R_t \subseteq \binom{V}{2} \setminus E$: unresolved pairs between two parts are all edges or all non-edges.

For $r \in \mathbb{N} \cup \{\infty\}$, a part $A$ of a partition $\mathcal{P}$ is $r$-reachable from a vertex $v$ if some path of length at most $r$ in the graph $(V, R)$ of resolved pairs leads from $v$ into $A$; the radius-$r$ width of $(\mathcal{P}, R)$ is the maximum over vertices $v$ of the number of parts $r$-reachable from $v$. The radius-$r$ width of a merge sequence is the maximum, over $t = 2, \dots, m$, of the radius-$r$ width of $(\mathcal{P}_{t-1}, R_t)$. The *radius-$r$ merge-width* $\mathrm{mw}_r(G)$ is the least radius-$r$ width of a merge sequence of $G$, and a class has *bounded merge-width* if $\sup_{G} \mathrm{mw}_r(G) < \infty$ for every finite $r$.

**Background remarks (not part of the definition).** The index offset, pairing $\mathcal{P}_{t-1}$ with $R_t$, lets one step perform many merges at once. Merge sequences are equivalent to *construction sequences*, which start from the partition into singletons with every pair unresolved and perform one operation at a time: merge two parts, or resolve all unresolved pairs between two parts $A$ and $B$ (possibly $A = B$) positively, as edges, or negatively, as non-edges; for every $r \in \mathbb{N} \cup \{\infty\}$ the two kinds of sequences give the same radius-$r$ widths.

## Depends on

None.

## Proof depends on

None.

## Expansion

A separate page should define construction sequences and state the equivalence with merge sequences (Lemma 3.3 of the source) as a lemma.

## Sources

- J. Dreier and S. Toruńczyk, "Merge-width and first-order model checking", STOC 2025, 1944–1955, [doi:10.1145/3717823.3718259](https://doi.org/10.1145/3717823.3718259); read in the full version [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1) (25 February 2025, [PDF](https://arxiv.org/pdf/2502.18065v1) and TeX source), whose numbering is cited here: abstract and Section 1, boxed paragraph "Merge-width" (construction sequences and their three operations), Section 3.1, Definitions 3.1 and 3.2 (merge sequences, radius-$r$ width, merge-width, bounded merge-width) and Lemma 3.3 (equivalence of merge sequences and construction sequences).
