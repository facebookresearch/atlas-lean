# Polynomial absorption time

Let $n \ge 3$, let $W_R$ be a row-stochastic weight matrix on
`Fin n` with $w^R_{xy} \le c w^R_{yx}$ for all $x$ and $y$ (an undirected graph whose two weights
on each edge have ratio at most $c$), and let $r \ge 2c (1 + 1/(n - 2))$. With residents on $W_R$
and mutants on the clique $K_n$ (`cliqueWeights`), let $P$ be the matrix
`transitionMatrix WR (cliqueWeights n) r`. From every set of mutants $S$, the series over $t \ge 0$
of $\sum_T P^t(S, T)$, over the sets $T$ other than $\emptyset$ and `Fin n`, converges, and its
sum, the expected absorption time (`absorptionTime`), is at most $r n^2 / (r - c)$.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state, for an undirected
unweighted resident graph $G_R$, whose weights are $w^R_{xy} = 1 / \deg x$ on its edges, with
$w^R_{xy} / w^R_{yx} \le c$ on every edge, so that $c$ is at least the largest ratio
$\deg y / \deg x$ of the degrees of adjacent vertices, $G_M = K_n$, $n \ge 3$ and
$r \ge 2c (1 + 1/(n - 2))$, that the expected absorption time from every set of mutants is at most
$r n^2 / (r - c)$ (Theorem 19).

## Sources

- T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 7, Theorem 19; the weighted case is derived here.
