# Undirected residents against clique mutants

Let $c$ and $r$ be reals with $r > 2c$. For
every $\varepsilon > 0$ there is $N_0$ such that, for every $n \ge N_0$ and every row-stochastic
weight matrix $W_R$ on `Fin n` with $w^R_{xy} \le c w^R_{yx}$ for all $x$ and $y$, the fixation
probability of a single mutant (`fixationProb`) with residents on $W_R$ and mutants on the clique
$K_n$ (`cliqueWeights`) is at least $1 - c/r - \varepsilon$. The hypothesis on $W_R$ says that its
graph is undirected and that the two weights of each edge have ratio at most $c$. This reading
with explicit quantifiers, uniform over $W_R$, is derived here.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state, for an undirected
unweighted resident graph $G_R$, whose weights are $w^R_{xy} = 1 / \deg x$ on its edges, with
$w^R_{xy} / w^R_{yx} \le c$ on every edge, so that $c$ is at least the largest ratio
$\deg y / \deg x$ of the degrees of adjacent vertices, and $G_M = K_n$, a lower bound on the
fixation probability that tends to $1 - c/r$ as $n \to \infty$ when $r > 2c$ (Theorem 16).

## Sources

- T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 6, "Arbitrary Undirected Graphs vs Clique", Theorem 16; the weighted case and the quantified reading are derived here.
