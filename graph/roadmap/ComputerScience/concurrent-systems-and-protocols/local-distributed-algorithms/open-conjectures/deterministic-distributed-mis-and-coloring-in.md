# Deterministic Distributed MIS and (Delta+1)-Coloring in O(log n) LOCAL Rounds

Is there a deterministic LOCAL algorithm that computes a maximal independent set of every $n$-node graph in $O(\log n)$ rounds, and one that computes a proper $(\Delta+1)$-colouring in $O(\log n)$ rounds?

**Question.** Work in [the LOCAL model](../../distributed-execution-models/the-local-model.md): the network is a simple graph $G=(V,E)$ with $n$ nodes and maximum degree $\Delta$, nodes carry distinct identifiers from $\{1,\dots,n^{c}\}$ for a constant $c$, every node knows $n$, and computation proceeds in synchronous rounds of unbounded messages. A maximal independent set (MIS) is a set $I\subseteq V$ with no edge inside $I$ such that every vertex outside $I$ has a neighbour in $I$. A proper $(\Delta+1)$-colouring is a map $\chi:V\to\{1,\dots,\Delta+1\}$ with $\chi(u)\ne\chi(v)$ for every edge $uv$. Is there a constant $C$ and a deterministic LOCAL algorithm that, on every graph with $n$ nodes (and any $\Delta$, up to $n-1$), outputs an MIS within $C\log n$ rounds? The same question is asked for $(\Delta+1)$-colouring. No bound on $\Delta$ is assumed.

## Depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)

## Proof depends on

None.

## What would settle it

A deterministic algorithm achieving $O(\log n)$ rounds on all graphs settles the corresponding problem positively. A deterministic lower bound of $\omega(\log n)$ rounds on some family of $n$-node graphs settles it negatively. For MIS a positive answer would be optimal up to a factor $O(\log\log n)$, by the known lower bound; for $(\Delta+1)$-colouring no comparable lower bound is known, so the question could also be resolved by a faster algorithm.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Rozhoň and Ghaffari give the first deterministic polylogarithmic-round network decomposition, hence polylogarithmic-round MIS and $(\Delta+1)$-colouring. Ghaffari and Kuhn compute a $(\Delta+1)$-colouring deterministically in $O(\log^2\Delta\cdot\log n)$ rounds. Ghaffari and Grunau compute an MIS deterministically in $\widetilde{O}(\log^{5/3}n)$ rounds, and by known reductions the same bound applies to $(\Delta+1)$-colouring. Every deterministic MIS algorithm needs $\Omega(\min\{\Delta,\log n/\log\log n\})$ rounds (see [the maximal matching and MIS lower bound](../lcl-problems-and-the-locality-landscape/maximal-matching-mis-delta-lower-bound.md)), while for colouring only Linial's $\Omega(\log^{*}n)$ bound is known (see [Linial's colour reduction](../deterministic-colouring-and-mis-in-local-and-congest/linial-colour-reduction.md)). Randomized $O(\log n)$-round algorithms have long been known, such as [Luby's algorithm](../luby-s-maximal-independent-set-algorithm.md).

## Sources

- V. Rozhoň and M. Ghaffari, "Polylogarithmic-time deterministic network decomposition and distributed derandomization", STOC 2020, [arXiv:1907.10937](https://arxiv.org/abs/1907.10937).
- M. Ghaffari and C. Grunau, "Near-optimal deterministic network decomposition and ruling set, and improved MIS", FOCS 2024, [doi:10.1109/FOCS61266.2024.00007](https://doi.org/10.1109/FOCS61266.2024.00007).
- M. Ghaffari and F. Kuhn, "Deterministic distributed vertex coloring: simpler, faster, and without network decomposition", FOCS 2021, [arXiv:2011.04511v2](https://arxiv.org/abs/2011.04511v2).
- A. Balliu, S. Brandt, J. Hirvonen, D. Olivetti, M. Rabie and J. Suomela, "Lower bounds for maximal matchings and maximal independent sets", *Journal of the ACM* 68(5) (2021), [arXiv:1901.02441](https://arxiv.org/abs/1901.02441).
- N. Linial, "Locality in distributed graph algorithms", *SIAM Journal on Computing* 21(1) (1992).
