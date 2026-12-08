# The strict vector chromatic number equals theta of the complement

Let $G$ be a finite simple graph. The page assumes $G$ has at least one edge. Then

$$
\chi_{sv}(G) = \vartheta(\overline{G}) ,
$$

where $\vartheta$ is the Lovasz theta function.

## Proof sketch

Karger, Motwani and Sudan prove the theorem by semidefinite duality (Section 8, proof of Theorem 8.1). The strict vector coloring program minimizes $\alpha$ subject to a positive semidefinite Gram matrix with unit diagonal and entries equal to $\alpha$ on edges. Its dual maximizes $-\sum_i p_{ii}$ over positive semidefinite $P$ with $\sum_{i \ne j} p_{ij} \ge 1$ and $p_{ij} = 0$ for non-adjacent distinct $i, j$, and "By duality, the value of this SDP is $-1/(k-1)$ where $k$ is the strict vector chromatic number". Writing $P$ as the Gram matrix of vectors $v_i$, "The last constraint says that the vectors $v$ form an orthogonal labeling [24], i.e. that $\langle v_i, v_j\rangle = 0$ for $(i,j) \notin E$": an [orthogonal labeling](../theta-function-of-a-graph/is-orthogonal-labeling.md) of $G$ itself. Rescaling each labeling by the square root of $\mu = \sum_{i \ne j} \langle v_i, v_j\rangle$ turns the dual into maximizing $-\sum_i \langle v_i, v_i\rangle / \sum_{i \ne j} \langle v_i, v_j\rangle$ over orthogonal labelings of $G$, so that the strict vector chromatic number is the maximum of $\sum_{i,j} \langle v_i, v_j\rangle / \sum_i \langle v_i, v_i\rangle$ over them; that is, the maximum of $\sum_{i,j} \langle v_i, v_j\rangle$ over orthogonal labelings of $G$ with $\sum_i \langle v_i, v_i\rangle \le 1$, which they identify as "Lovász’s $\vartheta_3$ formulation of the $\vartheta$-function [24, page 287]", of $\vartheta(\overline{G})$, as their Theorem 8.1 states.

## Depends on

- [Vector colorings and the vector chromatic number](vector-colorings-and-vector-chromatic-number.md)
- [Lovász theta function](../theta-function-of-a-graph/lovasz-theta.md)

## Proof depends on

- [Orthogonal labeling of a graph](../theta-function-of-a-graph/is-orthogonal-labeling.md)

## Remarks

**The source's version.** Karger, Motwani and Sudan's Theorem 8.1 reads: "The strict vector chromatic number of $G$ is equal to $\vartheta(\overline{G})$." (Section 8). The source states it for every graph $G$; the statement above assumes $G$ has at least one edge.

Karger, Motwani and Sudan note that "the “vector chromatic number” lies between between [sic] the clique and chromatic number" (Section 4), and that "If a graph $G$ has a vector $k$-coloring then a vector $(k+\epsilon)$-coloring of the graph can be constructed in time polynomial in $k$, $n$, and $\log(1/\epsilon)$" (Lemma 3.2).

## Sources

- D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite Programming", Journal of the ACM 45(2) (1998), 246–265, Section 8, Theorem 8.1, arXiv:cs/9812008.
- L. Lovasz, "On the Shannon capacity of a graph", IEEE Transactions on Information Theory 25 (1979).
- D. E. Knuth, "The Sandwich Theorem", Electronic Journal of Combinatorics 1 (1994), arXiv:math/9312214.
