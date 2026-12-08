# Iterative compression

Let $\Pi$ be a class of graphs that contains the graph with no vertices and is closed under taking induced subgraphs and isomorphic copies: a graph isomorphic to an induced subgraph of a graph in $\Pi$ is in $\Pi$. For a simple graph $G$ with vertices $v_1, \dots, v_n$ in a fixed order and a budget $k \in \mathbb{N}$, a *solution* is a vertex set $X$ with $|X| \le k$ and $G - X \in \Pi$. Write $P_i = \{v_1, \dots, v_i\}$. Suppose a *compression step* is given that, for every $i$ and every $Z \subseteq P_i$ with $|Z| = k + 1$ and $G[P_i \setminus Z] \in \Pi$, either returns a set $Y \subseteq P_i$ with $|Y| \le k$ and $G[P_i \setminus Y] \in \Pi$ or correctly reports that no such set exists.

**Iterative compression** starts from $X_0 = \emptyset$ and, for $i = 0, \dots, n - 1$, puts $Z_{i+1} = X_i \cup \{v_{i+1}\}$: if $|Z_{i+1}| \le k$, it takes $X_{i+1} = Z_{i+1}$; otherwise it applies the compression step to $P_{i+1}$ and $Z_{i+1}$, stops if that step reports that no set exists, and takes $X_{i+1}$ to be the returned set otherwise. It returns either the last set $X_n$, which is a solution for $G$, or, when the compression step reports that no set exists, the report that $G$ has no solution.

## Remarks

**The source's claims beyond the statement above.**

> We proceed iteratively. Suppose that for some $i > k$, we have constructed a vertex cover $X_i$ of $G_i$ of size at most $k$. Then in graph $G_{i+1}$, set $Z_{i+1} := X_i \cup \{v_{i+1}\}$ is a vertex cover of size at most $k + 1$. If actually $|Z_{i+1}| \le k$ then we are done: we can simply put $X_{i+1} = Z_{i+1}$ and proceed to the next iteration. Otherwise we have $|Z_{i+1}| = k + 1$, and we need to compress the too large solution.

— M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk and S. Saurabh, *Parameterized Algorithms*, Section 4.1, p. 79, for Vertex Cover.

> The central idea here is to design an FPT algorithm which for a given $(k + 1)$-sized solution for a problem either compresses it to a solution of size at most $k$ or proves that there is no solution of size at most $k$. This is known as the compression step of the algorithm.

— ibid., Section 4.1, p. 79.

> In order to stop in the case when some intermediate instance turns out to be incompressible, the problem must have the property that the optimum solution size in any intermediate instance is at most the optimum solution size in the whole graph.

— ibid., Section 4.1, pp. 79–80.

## Sources

- B. Reed, K. Smith and A. Vetta, "Finding Odd Cycle Transversals", Operations Research Letters 32(4), 2004.
- M. Cygan, F. V. Fomin, L. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk and S. Saurabh, "Parameterized Algorithms", Springer, 2015, Sections 4.1 and 4.1.1 (pp. 79–80).
