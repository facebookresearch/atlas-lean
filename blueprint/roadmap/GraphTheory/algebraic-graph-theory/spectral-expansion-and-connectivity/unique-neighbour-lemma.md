# Unique-neighbour lemma for bipartite vertex expanders

Let $G$ be a finite simple graph with decidable adjacency, and let $L,R\subseteq V(G)$ be disjoint sets such that every edge has one endpoint in $L$ and the other in $R$; $L\cup R$ need not equal $V(G)$. Let $c$ be a nonnegative integer, and take $\gamma,\varepsilon\in\mathbb R$ in part 2. For $S \subseteq L$ let $N(S)$ be the set of vertices of $R$ adjacent to at least one vertex of $S$, and $U(S)$ the set of those adjacent to exactly one vertex of $S$.

1. If every vertex of $L$ has degree at most $c$, then every $S \subseteq L$ has $2|N(S)| \le |U(S)| + c|S|$, and for every real $\alpha$, $|N(S)| \ge \alpha|S|$ implies $|U(S)| \ge (2\alpha - c)|S|$.
2. If every vertex of $L$ has degree $c$, $\gamma \ge 0$ and $\varepsilon < 1/2$, and every $S \subseteq L$ with $|S| \le \gamma |L|$ has $|N(S)| \ge c(1 - \varepsilon)|S|$, then every such $S$ has

$$|U(S)| \ge c(1 - 2\varepsilon)\,|S|.$$

## Sources

- V. Guruswami, A. Rudra, M. Sudan, "Essential Coding Theory", draft book, version of 26 August 2025, Section 11.3.1, Lemma 11.3.4 (with Definition 11.2.2 and Definition 11.3.3), for part 2. The source does not state part 1, which uses the same incidence count.
- M. Sipser, D. A. Spielman, "Expander Codes", IEEE Transactions on Information Theory, 1996.
