# Agarwal–Edelsbrunner–Schwarzkopf–Welzl Euclidean minimum spanning trees

Computing a Euclidean minimum spanning tree in fixed dimension reduces to bichromatic closest pair computations with at most a polylogarithmic overhead, which yields subquadratic randomized algorithms in every fixed dimension d at least three.

**Theorem (Agarwal, Edelsbrunner, Schwarzkopf and Welzl, 1991).** Let $d \ge 3$ be fixed. Running times are in the real RAM model (exact arithmetic on real numbers at unit cost). For finite red and green sets $R, G \subset \mathbb{R}^d$ the *bichromatic closest pair* problem asks for $(r, g) \in R \times G$ minimizing $\|r - g\|$. Let $F_d(n, m)$ be a bound on the (worst-case, or expected) running time of an algorithm for this problem with $|R| = n \ge 1$, $|G| = m \ge 1$, nondecreasing in each argument. Then, by the reduction of the source, a Euclidean minimum spanning tree of any set of $N \ge 2$ points in $\mathbb{R}^d$ can be computed in (worst-case, respectively expected) time $O(F_d(N, N) \log^d N)$; the source further states that the factor $\log^d N$ can be dropped when $F_d(N, N) = \Omega(N^{1+\alpha})$ for some $\alpha > 0$. With the randomized bichromatic closest pair algorithms of the same paper, of expected time $O((nm \log n \log m)^{2/3} + m \log^2 n + n \log^2 m)$ in $\mathbb{R}^3$ and $O((nm)^{1 - 1/(\lceil d/2 \rceil + 1) + \varepsilon} + m \log n + n \log m)$ in $\mathbb{R}^d$, $d \ge 4$, for every fixed $\varepsilon > 0$ (both for $n, m \ge 2$), a Euclidean minimum spanning tree of $N \ge 2$ points is computed in expected time $O(N^{4/3} \log^{4/3} N)$ in $\mathbb{R}^3$ and $O(N^{2 - 2/(\lceil d/2 \rceil + 1) + \varepsilon})$ in $\mathbb{R}^d$, $d \ge 4$.

These complexity statements, including the removal of the logarithmic factor and the exponents for $d = 3$, are the source's; the expansion below proves only the correctness lemma behind the reduction, and does not reconstruct the source's recursive procedure or its cost summation. For $d \ge 4$ the factor $\log^d N$ is in any case absorbed by $N^{\varepsilon}$.

## Expansion

*Correctness lemma.* Fix a total order on pairs refining the order by length (ties broken by indices), so that the minimum spanning tree $T$ for this order is unique and is a Euclidean minimum spanning tree. Cover all pairs of the input by complete bipartite graphs $R_i \times G_i$. By the cycle property, an edge $pq$ of $T$ with $p \in R_i$, $q \in G_i$ is not the largest edge of any cycle of the complete graph, hence of any cycle of $R_i \times G_i$, so it belongs to the minimum spanning forest of $R_i \times G_i$ for the same order. Thus $T$ is the minimum spanning tree of the union of these bichromatic forests.

*What the lemma does not give.* A single bichromatic closest pair query per biclique does not extract the needed edges: for points at coordinates $0, 1, 3, 4$ on a line, cover the pairs by the biclique $\{0, 3\} \times \{1, 4\}$ and the two singleton bicliques $\{0\} \times \{3\}$ and $\{1\} \times \{4\}$. All three edges $\{0,1\}, \{1,3\}, \{3,4\}$ of $T$ belong to the large biclique, which a closest pair query reports only one of, while the singleton bicliques contribute the non-tree edges $\{0,3\}$ and $\{1,4\}$. The source therefore computes the tree by a recursive procedure whose steps are bichromatic closest pair computations on classes that change as components are merged, and its running-time analysis sums the costs of these calls over the recursion; both are taken from the source. The bichromatic closest pair algorithms use nearest-neighbour searching via random sampling and the lifting of points to halfspace range searching in one dimension higher.

Key unstated prerequisites needed before this node is ready for formalization:

- Cycle and cut properties of minimum spanning trees with a fixed tie-breaking order on pairs
- Covering all pairs of a point set by complete bipartite graphs through a recursive decomposition
- The source's recursive extraction of the tree by bichromatic closest pair computations and its cost analysis
- Bichromatic closest pair via nearest-neighbour searching, random sampling and the lifting map

## Depends on

None.

## Proof depends on

None.

## Sources

- P. K. Agarwal, H. Edelsbrunner, O. Schwarzkopf and E. Welzl, "Euclidean minimum spanning trees and bichromatic closest pairs", *Discrete & Computational Geometry* 6 (1991), 407–422, [https://doi.org/10.1007/bf02574698](https://doi.org/10.1007/bf02574698) (main results, stated in the abstract: the reduction to bichromatic closest pair and the algorithms in three and higher dimensions).
- P. K. Agarwal, H. Edelsbrunner, O. Schwarzkopf and E. Welzl, "Euclidean minimum spanning trees and bichromatic closest pairs", record with the authors' abstract in the ISTA research repository, [https://research-explorer.ista.ac.at/record/4061](https://research-explorer.ista.ac.at/record/4061) (abstract: the reduction of the minimum spanning tree to bichromatic closest pairs and the exponents in three and higher dimensions).
