# Growth of walk counts by total size

Let $V$ be the nonempty vertex set of a finite directed multigraph. Give every edge $e$ a positive integer size $s(e)$ and weight $1$. The transfer matrix has entries $T_{ij}(z)=\sum_{e:i\to j}z^{s(e)}$. For $i,j\in V$ let $F_{ij}(z)$ be the $(i,j)$ entry of $(I-T(z))^{-1}$: its coefficient of $z^n$ counts walks from $i$ to $j$ of total size $n$.

Replace each edge of size $m$ by a chain of $m$ unit edges, using $m-1$ new intermediate vertices for that edge. Let $G$ be the adjacency matrix after this replacement, counting edges with multiplicity. Assume that $G^k$ has positive entries for some integer $k\ge1$, and let $\lambda$ be its spectral radius. For original vertices $i,j$ there are positive constants $\phi_{ij}$ and a real $\eta$ with $0\le\eta<\lambda$ such that

$$[z^n]F_{ij}(z)=\phi_{ij}\lambda^n+O(\eta^n)\qquad(n\to\infty).$$

## Depends on

- [Transfer matrices of sized graphs](transfer-matrix-of-a-sized-graph.md)
- [Walk generating functions by total size](sized-walk-resolvent.md)

## Proof depends on

- [Walk length generating functions](walk-length-resolvent.md)
- [Coefficients of walk generating functions for a primitive matrix](primitive-walk-coefficients.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), Cambridge University Press, first edition (2009). Section V.6.1, Definitions V.7–V.8, (108) with unit weights, and Proposition V.9, p. 357. Section V.6.2, pp. 357–358 (edge subdivision, equality of the original-endpoint series with the entries of the unit-edge resolvent, and application of Theorem V.7); Corollary V.1(i), (109), p. 358. Definitions V.5–V.6 and Note V.31(ii), pp. 341–342 (positive-power criterion on the expanded graph); Theorem V.7, p. 343 and top of p. 344 (spectral radius and strict positivity of the entry coefficients).
