# Shortest augmenting paths keep a matching extreme

Let $G = (V, E)$ be a finite graph with edge weights $w : E \to \mathbb{R}$, and write $w(F) = \sum_{e \in F} w(e)$ for $F \subseteq E$. Call a matching $M$ *extreme* if $w(M) \ge w(N)$ for every matching $N$ with $|N| = |M|$. For a matching $M$, give each edge $e$ the length $l(e) = w(e)$ if $e \in M$ and $l(e) = -w(e)$ if $e \notin M$; the length of a path is the sum of the lengths of its edges. If $M$ is extreme and $P$ is an [$M$-augmenting path](../../../../GraphTheory/matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/berge-s-lemma/is-augmenting-walk.md) whose length is minimum among all $M$-augmenting paths, then the matching $M \triangle E(P)$, obtained by exchanging the edges of $P$ in and out of $M$, is extreme.

The empty matching is extreme, since it is the only matching with no edge. Starting from it and augmenting each time along an augmenting path of minimum length therefore gives extreme matchings $M_0, M_1, \dots$ with $|M_k| = k$, until a matching with no augmenting path is reached. When $M$ has no augmenting path, the statement is vacuous.

## Depends on

- [Augmenting path](../../../../GraphTheory/matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/berge-s-lemma/is-augmenting-walk.md): the $M$-augmenting paths over which the minimum is taken (stated there for simple graphs).
- [Augmenting along a path (Hopcroft–Karp, Lemma 1)](../../../../GraphTheory/matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/berge-s-lemma/symm-diff-is-matching.md): $M \triangle E(P)$ is a matching with $|M| + 1$ edges (stated there for simple graphs).

## Proof depends on

- [Disjoint augmenting paths in a symmetric difference (Hopcroft–Karp, Theorem 1)](../../../../GraphTheory/matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/berge-s-lemma/exists-disjoint-augmenting-walks.md): for an extreme matching $N$ with $|N| = |M| + 1$, the symmetric difference of $M$ and $N$ contains an $M$-augmenting path $Q$ (stated there for simple graphs); exchanging the edges of $Q$ then turns $N$ into a matching with $|M|$ edges, of weight $w(N) + l(Q)$.
- [Augmenting along a path (Hopcroft–Karp, Lemma 1)](../../../../GraphTheory/matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/berge-s-lemma/symm-diff-is-matching.md): $M \triangle E(P)$ is a matching one edge larger than $M$.

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, version of 23 March 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §3.5, p. 47: the weight (21), extreme matchings, the length function (22) and Proposition 1 with its proof; p. 48, first paragraph: the sequence of extreme matchings $M_0, M_1, \dots$ with $|M_k| = k$. §3.2, pp. 40–41: $M$-augmenting paths (6) and the matching (7). That the empty matching is extreme is immediate.
