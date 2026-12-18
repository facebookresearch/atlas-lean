# Iterative compression

Let $\Pi$ be a class of graphs that contains the graph with no vertices and is closed under isomorphism and under taking induced subgraphs. For a simple graph $G$ with vertices $v_1, \dots, v_n$ in a fixed order and a budget $k \in \mathbb{N}$, a *solution* is a vertex set $X$ with $|X| \le k$ and $G - X \in \Pi$. Write $P_i = \{v_1, \dots, v_i\}$. Suppose a *compression step* is given that, for every $i$ and every $Z \subseteq P_i$ with $|Z| = k + 1$ and $G[P_i \setminus Z] \in \Pi$, either returns a set $Y \subseteq P_i$ with $|Y| \le k$ and $G[P_i \setminus Y] \in \Pi$ or correctly reports that no such set exists.

**Iterative compression** starts from $X_0 = \emptyset$ and, for $i = 0, \dots, n - 1$, puts $Z_{i+1} = X_i \cup \{v_{i+1}\}$: if $|Z_{i+1}| \le k$, it takes $X_{i+1} = Z_{i+1}$; otherwise it applies the compression step to $P_{i+1}$ and $Z_{i+1}$, stops if that step reports that no set exists, and takes $X_{i+1}$ to be the returned set otherwise. If it does not stop, its result is $X_n$, a solution for $G$; if it stops, its result is the certificate that $G$ has no solution.

## Remarks

**The source's claims beyond the statement above.** For Vertex Cover, M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk and S. Saurabh (*Parameterized Algorithms*, Section 4.1, p. 79) work iteratively: given, for some $i > k$, a vertex cover $X_i$ of $G_i$ with at most $k$ vertices, the set $Z_{i+1} := X_i \cup \{v_{i+1}\}$ covers $G_{i+1}$ with at most $k + 1$ vertices. If in fact $|Z_{i+1}| \le k$, one takes $X_{i+1} = Z_{i+1}$ and moves on; otherwise $|Z_{i+1}| = k + 1$ and this oversized solution has to be compressed.

The key step (ibid., Section 4.1, p. 79), called the compression step, is an FPT algorithm that receives a solution with $k + 1$ elements and either returns one with at most $k$ elements or certifies that none with at most $k$ exists.

Stopping early, once some intermediate instance cannot be compressed, is sound only if the problem guarantees that an intermediate instance never needs a larger optimum than the whole graph does (ibid., Section 4.1, pp. 79–80).

## Sources

- B. Reed, K. Smith and A. Vetta, "Finding Odd Cycle Transversals", Operations Research Letters 32(4), 2004.
- M. Cygan, F. V. Fomin, L. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk and S. Saurabh, "Parameterized Algorithms", Springer, 2015, Sections 4.1 and 4.1.1 (pp. 79–80).
