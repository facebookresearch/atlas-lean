# Bounded merge-width: bounded expansion and twin-width classes, and bounded flip-width

Bounded [merge-width](merge-width.md) sits between the two great sources of tractable graph classes and bounded flip-width.

**Theorem (Dreier and Toruńczyk).**

1. Every graph class of bounded twin-width has bounded merge-width.
2. Every graph class of bounded expansion has bounded merge-width.
3. Every class of bounded merge-width has bounded [flip-width](flip-width.md).
4. If $\mathcal{C}$ has bounded merge-width and $\varphi(x, y)$ is a first-order formula, then $\{\varphi(G) : G \in \mathcal{C}\}$ has bounded merge-width, where $\varphi(G)$ has vertex set $V(G)$ and an edge $uv$ for $u \ne v$ with $G \models \varphi(u, v)$.

Twin-width and bounded expansion are defined as on the [flip-width inclusion page](bounded-flip-width-contains-bounded-expansion-and-twin-width.md). For item 1, a contraction sequence of a graph of twin-width $d$ converts, in time linear in the number of vertices, into a construction sequence whose radius-$r$ width is bounded in terms of $d$ and $r$; for item 2, a total order with small weak colouring numbers converts into a construction sequence. Item 4 shows that classes of structurally bounded expansion have bounded merge-width; rephrased, if a class of bounded merge-width [transduces](first-order-transduction-of-graph-classes.md) a class $\mathcal{D}$, then $\mathcal{D}$ has bounded merge-width.

The authors conjecture that the converse of item 3 holds, so that bounded merge-width and bounded flip-width would be the same class property; merge sequences would then be monotone strategies for the flipper game, as tree decompositions are for the Cops and Robber game. Nowhere dense classes have almost bounded merge-width: for each fixed $r$, every $n$-vertex graph of the class has radius-$r$ merge-width at most $n^{o(1)}$.

## Depends on

- [Merge-width](merge-width.md)
- [Flip-width](flip-width.md)
- [Classes of bounded expansion, clique-width or twin-width have bounded flip-width](bounded-flip-width-contains-bounded-expansion-and-twin-width.md)

## Proof depends on

- [Merge-width](merge-width.md)
- [Flip-width](flip-width.md)
- [Classes of bounded expansion, clique-width or twin-width have bounded flip-width](bounded-flip-width-contains-bounded-expansion-and-twin-width.md)

## Expansion

Items 1–4 and the nowhere dense statement are separate results for separate pages; almost bounded merge-width needs a definition page. The proofs use weak colouring numbers (no ATLAS page) and the restrained flip sequences of Section 7.

## Sources

- J. Dreier and S. Toruńczyk, "Merge-width and first-order model checking", STOC 2025, 1944–1955, [doi:10.1145/3717823.3718259](https://doi.org/10.1145/3717823.3718259); read in the full version [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), whose numbering is cited here: Section 1, Example 1.3 (from contraction sequences), Theorem 1.4, Theorem 1.6, Theorem 1.7 and the conjectured converse, Theorem 1.12 with the transduction paragraph and Corollary 1.13 after it, the definition of almost bounded merge-width, Theorem 1.14 (nowhere dense classes have almost bounded merge-width); proofs in Sections 6–7.
