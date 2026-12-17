# Zenklusen's 3/2-approximation for path TSP

Zenklusen gives a 3/2-approximation for the metric path TSP, where the tour must start and end at prescribed points. A dynamic program over the $s$–$t$ cuts of Held–Karp load below $3$ produces a point that is cheap and well behaved on these cuts, after which Christofides-type parity correction costs at most half the optimum.

**Theorem (Zenklusen, 2019).** Let $V$ be a finite set with $|V| \ge 2$, let $c \colon V \times V \to \mathbb{R}_{\ge 0}$ be a metric ($c(u,u) = 0$, $c(u,v) = c(v,u)$ and $c(u,w) \le c(u,v) + c(v,w)$), and let $s, t \in V$ be distinct. The *metric path TSP* asks for a Hamiltonian path in the complete graph on $V$ with endpoints $s$ and $t$ of minimum cost $\mathrm{OPT} = \min_P \sum_{e \in P} c(e)$. There is a polynomial-time algorithm that outputs such a path of cost at most

$$
\tfrac{3}{2}\,\mathrm{OPT}.
$$

## Expansion

Let $x^{\ast}$ be an optimal solution of the Held–Karp relaxation for path TSP: $x \ge 0$ on the edges of the complete graph with $x(\delta(v)) = 2$ for $v \notin \{s, t\}$, $x(\delta(s)) = x(\delta(t)) = 1$, $x(\delta(U)) \ge 1$ for every $s$–$t$ cut $\delta(U)$ ($s \in U$, $t \notin U$), and $x(\delta(U)) \ge 2$ for every other cut with $\emptyset \ne U \subsetneq V$. Zenklusen considers the family $\mathcal{B}$ of all $s$–$t$ cuts of $x^{\ast}$-load less than $3$, which is polynomially bounded by Karger's bound on near-minimum cuts and which need not form a chain. A point $y$ of the path Held–Karp polytope is called $\mathcal{B}$-good if every cut $C \in \mathcal{B}$ either has $y(C) \ge 3$ or is crossed by $y$ in an integral way by exactly one edge with $y_e = 1$. An optimal Hamiltonian $s$–$t$ path is $\mathcal{B}$-good, since it crosses every $s$–$t$ cut an odd number of times. Zenklusen's main technical theorem computes a $\mathcal{B}$-good point $y$ of cost at most $\mathrm{OPT}$; the cuts crossed exactly once form a chain, and it is over this chosen chain that a dynamic program, combined with linear optimization over the path Held–Karp polytope on the parts between consecutive chosen cuts, operates.

From $y$ one obtains a spanning tree $T$ with $c(T) \le c(y)$ that crosses each chosen cut exactly once. Let $Q$ be the set of vertices of wrong parity in $T$ with respect to $\{s, t\}$. The parity correction is paid for by exhibiting a fractional point in the dominant of the $Q$-join polytope (Edmonds–Johnson) built as a combination of $x^{\ast}$ and $y$: every $Q$-odd cut is either not an $s$–$t$ cut, where $x^{\ast}$ has load at least $2$, or an $s$–$t$ cut of $x^{\ast}$-load at least $3$, or a cut in $\mathcal{B}$ of $y$-load at least $3$, since cuts crossed once by $T$ are not $Q$-odd. This certificate costs at most $\frac12 \mathrm{OPT}$, so the tree plus a minimum-cost $Q$-join costs at most $\frac32 \mathrm{OPT}$, and shortcutting gives the path.

Key unstated prerequisites needed before this node is ready for formalization:

- The path Held–Karp relaxation with its degree and cut constraints.
- Christofides-type construction: a spanning tree plus a minimum-cost $Q$-join, $Q$ the set of vertices of wrong parity with respect to $\{s, t\}$, gives an $s$–$t$ walk, shortcut to a Hamiltonian path by the triangle inequality.
- Edmonds–Johnson description of the $Q$-join dominant.
- Karger's bound on the number of cuts of value at most a constant times the minimum.
- Zenklusen's theorem computing a $\mathcal{B}$-good point of cost at most $\mathrm{OPT}$ by dynamic programming over chains of singly crossed cuts.

## Depends on

None.

## Proof depends on

- [Christofides' 3/2-approximation for metric TSP](../../metric-k-center-steiner-tree-and-tsp/christofides-three-halves.md)
- [Wolsey's bound: tree plus minimum T-join costs at most 3/2 of the subtour LP](../../metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/wolsey-three-halves-subtour.md)

## Sources

- R. Zenklusen, "A 1.5-approximation for path TSP", Proceedings of the 30th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2019), 1539–1549, [https://doi.org/10.1137/1.9781611975482.93](https://doi.org/10.1137/1.9781611975482.93) (Theorem 1 (the $1.5$-approximation); Theorem 5 and Lemma 6 for the $\mathcal{B}$-good point over $s$–$t$ cuts of load less than $3$ and its dynamic program).
