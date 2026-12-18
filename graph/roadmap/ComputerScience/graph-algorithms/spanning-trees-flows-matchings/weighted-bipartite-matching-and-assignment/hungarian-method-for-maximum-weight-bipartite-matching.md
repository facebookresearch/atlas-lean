# The Hungarian method for maximum-weight bipartite matching

Let $G = (V, E)$ be a finite bipartite graph with colour classes $U$ and $W$ and edge weights $w : E \to \mathbb{R}$, and write $w(F) = \sum_{e \in F} w(e)$ for $F \subseteq E$. For a matching $M$, let $D_M$ be the directed graph on $V$ that orients each edge $e = uw$ with $u \in U$ and $w \in W$ from $w$ to $u$ if $e \in M$ and from $u$ to $w$ if $e \notin M$, with arc length $l(e) = w(e)$ if $e \in M$ and $l(e) = -w(e)$ if $e \notin M$, and let $U'_M$ and $W'_M$ be the vertices of $U$ and of $W$ that lie on no edge of $M$.

The *Hungarian method* starts from $M_0 = \emptyset$. Given $M_k$, if $D_{M_k}$ has a directed path from a vertex of $U'_{M_k}$ to a vertex of $W'_{M_k}$, it takes such a path $P$ of minimum length and sets $M_{k+1} = M_k \triangle E(P)$; otherwise it stops. Then:

1. a directed path of minimum length in $D_{M_k}$ from $U'_{M_k}$ to $W'_{M_k}$ is an [$M_k$-augmenting path](../../../../GraphTheory/matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/berge-s-lemma/is-augmenting-walk.md) of minimum length for $l$, so $M_{k+1}$ is a matching with $k + 1$ edges;
2. every $M_k$ is *extreme*, that is, $w(M_k) \ge w(N)$ for every matching $N$ with $k$ edges;
3. the method stops at $M_\nu$, where $\nu$ is the maximum number of edges of a matching of $G$, and a matching of largest weight among $M_0, M_1, \dots, M_\nu$ is a maximum-weight matching of $G$;
4. for rational weights, computing each shortest path by the Bellman–Ford method, the method uses $O(|V|^2(|E|+1))$ unit-cost arithmetic and bookkeeping operations.

Weights may be negative, and then the heaviest $M_k$ may be the empty matching, of weight $0$. When $E = \emptyset$ the method stops at once, and $M_0 = \emptyset$ is a maximum-weight matching.

## Depends on

- [Augmenting path](../../../../GraphTheory/matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/berge-s-lemma/is-augmenting-walk.md): the paths of item 1 (stated there for simple graphs).

## Proof depends on

- [Shortest augmenting paths keep a matching extreme](shortest-augmenting-paths-keep-matchings-extreme.md): item 2, by induction from $M_0$.
- [An extreme bipartite matching leaves no negative alternating circuit](no-negative-alternating-circuits-for-extreme-matchings.md): $D_{M_k}$ has no directed circuit of negative length, so shortest paths exist and the Bellman–Ford method finds them.
- [Shortest walks without negative circuits and the Bellman–Ford method](../../shortest-paths/shortest-walks-and-bellman-ford-for-arbitrary-lengths.md): each shortest path in $O(|V|(|E|+1))$ such operations (item 4).
- [Berge's lemma](../../../../GraphTheory/matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/berge-s-lemma/berge.md): when no augmenting path exists, the current matching has maximum size (item 3).

## Remarks

The source's claims beyond the statement above. The source states the $O(|V|^2|E|)$ bound for real weights (§3.5, Theorem 3.6, p. 48), with a proof that runs the Bellman–Ford method, which it states for rational lengths (§1.3, Corollary 1.10a, p. 14). It also states, without proof, that carrying vertex potentials that make the lengths nonnegative allows Dijkstra's method and gives an $O(|V|(|E| + |V| \log |V|))$ algorithm (§3.5, remark after Theorem 3.6, p. 48); [The Hungarian method with vertex potentials and Dijkstra's method](hungarian-method-with-potentials-and-dijkstra.md) is the node for that refinement.

Other pages state these related results. [The assignment problem as a maximum-weight bipartite matching problem](assignment-problem-as-maximum-weight-matching.md) reduces minimum-cost assignment to this problem, and [Egerváry's theorem on maximum-weight bipartite matchings](../../../../GraphTheory/matchings-and-flows/k-nig-s-theorem/egervary-weighted-matching-theorem.md) gives the min–max relation that certifies the optimum.

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, version of 23 March 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §3.5, p. 48: the sequence $M_0, M_1, \dots$ of extreme matchings and the maximality of the heaviest one, the reduction of a minimum-length augmenting path to a minimum-length directed path from $U'$ to $W'$, and Theorem 3.6 with its proof (Bellman–Ford, Corollary 1.10a); §3.4, p. 45: the orientation (19), the sets (20) and the iteration until no augmenting path exists; §3.2, Theorem 3.2, p. 41 (Berge's lemma).
- H. W. Kuhn, "The Hungarian method for the assignment problem", *Naval Research Logistics Quarterly* 2 (1955), 83–97 (not read; unverified): named by the source above as the origin of the method (§3.5, p. 47).
