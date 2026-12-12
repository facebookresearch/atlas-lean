# Odd cycle transversal compression via minimum vertex separators

Let $G$ be the finite simple graph of an odd cycle transversal instance on vertices $\{0,\dots,n-1\}$, with natural-number budget $k$. Let $Z$ be an odd cycle transversal of $G$ with $|Z| = k + 1$, and fix a proper $2$-colouring $f^*$ of $G - Z$. A _guess_ splits $Z$ into a part $Z_0$ kept in the transversal and two parts $Z_1, Z_2$ that receive colours $1$ and $2$, with $Z_1$ and $Z_2$ independent in $G$; there are at most $3^{k+1}$ guesses. For a guess let $B_1 = N(Z_2) \setminus Z$ and $B_2 = N(Z_1) \setminus Z$, the vertices that must receive colour $1$, respectively $2$, unless deleted; let $B_c^* = (f^*)^{-1}(c)$; and let $C = (B_1 \cap B_2^*) \cup (B_2 \cap B_1^*)$ and $R = (B_1 \cap B_1^*) \cup (B_2 \cap B_2^*)$. Then $G$ has an odd cycle transversal $X'$ with $|X'| \le k$ and $X' \cap Z = Z_0$ such that some proper $2$-colouring of $G - X'$ gives colour $c$ to every vertex of $Z_c$ ($c = 1, 2$) if and only if some set $X \subseteq V(G) \setminus Z$ with $|Z_0| + |X| \le k$ separates $C$ from $R$ in $G - Z$, that is, no connected component of $G - Z - X$ contains both a vertex of $C \setminus X$ and a vertex of $R \setminus X$; then, for every such separator, $X' = Z_0 \cup X$ is such a transversal and certifies feasibility of the instance. The additive budget is equivalent to $|X| \le k - |Z_0|$ when $|Z_0| \le k$ and excludes over-budget kept parts without relying on truncated natural-number subtraction. The separator avoids $Z$ but may contain vertices of $C \cup R$, and a minimum one is computed by maximum flow on the vertex-split network of $G - Z$ (Cygan et al., Section 4.1.1, guessing $Z_0 = X' \cap Z$, and Section 4.4, Lemmas 4.15 and 4.16, with $W = Z_1 \cup Z_2$ in $G - Z_0$) (not read; unverified). In this network every vertex has an entry-to-exit arc of capacity one, including vertices of $C \cup R$; each graph edge gives arcs from exit to entry in both directions, the source is joined to entries of $C$, and exits of $R$ are joined to the sink, all with capacity $n+1$; all other capacities are zero. A maximum integral flow exists. For every maximum integral flow, the vertices whose entries are reachable from the source in the residual network but whose exits are not form a minimum separator, and its cardinality equals the flow value.

## Proof sketch

A proper $2$-colouring of $G - Z - X$ that agrees with $B_1$ and $B_2$ extends to $G - X'$ by colouring $Z_c$ with $c$, since $Z_1, Z_2$ are independent and every neighbour outside $Z$ of $Z_1$ (of $Z_2$) has colour $2$ (colour $1$); conversely, a colouring of $G - X'$ as required restricts to one of $G - Z - X$ with $X = X' \setminus Z_0$. Comparing such a colouring with $f^*$, adjacent vertices outside $X$ either both keep or both change their colour, so each component of $G - Z - X$ keeps or flips $f^*$ as a whole; the vertices of $C$ must flip and those of $R$ must keep, which is possible exactly when no component meets both.

## Expansion

Statement prerequisites:

- [Iterative compression](iterative-compression.md)
- [Vertex cuts separating two vertices](../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/menger-s-theorem/is-stvertex-cut.md)
- [Feasible odd cycle transversal instances](../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/odd-cycle-transversal/odd-cycle-transversal-feasible.md)

## Sources

- B. Reed, K. Smith and A. Vetta, "Finding Odd Cycle Transversals", Operations Research Letters 32(4), 2004.
- F. Hüffner, "Algorithm Engineering for Optimal Graph Bipartization", Journal of Graph Algorithms and Applications 13(2), 2009, Section 4.2.
- M. Cygan, F. V. Fomin, L. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk and S. Saurabh, "Parameterized Algorithms", Springer, 2015, Section 4.1.1 (p. 80) and Section 4.4, Lemmas 4.15 and 4.16 (pp. 92-94); authors' copy: <https://www.mimuw.edu.pl/~malcin/book/parameterized-algorithms.pdf>.

Hüffner builds the vertex-split network. The sources do not state its capacities, the existence of a maximum integral flow, or the minimum separator read off residual reachability.
