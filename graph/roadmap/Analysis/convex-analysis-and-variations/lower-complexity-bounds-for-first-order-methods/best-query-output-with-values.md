# Best-query output using value queries

Let $X$ be a nonempty set and let $T$ be a positive integer. Write $\mathcal P(X)$ for the set of all subsets of $X$. The best-query output correspondence is the map $B_T:(X\times\mathbb R)^T\to\mathcal P(X)$ defined by $B_T((x_s,v_s)_{s=1}^T)=\{x_j:1\le j\le T,\ v_j=\min_{1\le s\le T}v_s\}$. The points may repeat, and the returned set is nonempty. When $v_s=f(x_s)$ is the reply of a zeroth-order oracle for an objective $f:X\to\mathbb R$ at each $x_s$, the members of this set are exactly the outputs permitted by the best-query rule; no tie-breaking is prescribed.

## Depends on

None.

## Proof depends on

None.

## Sources

- Sébastien Bubeck, "Convex Optimization: Algorithms and Complexity", Foundations and Trends in Machine Learning 8(3–4), 2015, doi:10.1561/2200000050, arXiv:1405.4980v2, Section 2.1, output rule immediately before Theorem 2.1, p. 245.
