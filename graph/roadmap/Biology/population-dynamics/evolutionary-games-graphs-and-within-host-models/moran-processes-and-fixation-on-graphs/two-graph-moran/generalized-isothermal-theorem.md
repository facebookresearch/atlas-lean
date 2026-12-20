# Generalized isothermal theorem

Let $W_R$ and $W_M$ be row-stochastic weight matrices on
a finite nonempty vertex set $V$ of size $n$, with $W_M$ irreducible (for all $i, j$ some power has
$(W_M^k)_{ij} > 0$), and let $r > 0$. If
1. $W_R$ and $W_M$ are doubly stochastic and
   $\sum_{j \ne i} w^R_{ji} = \sum_{j \ne i} w^M_{ji} = 1$ for every $i$, and
2. $w^R_{ij} + w^R_{ji} = w^M_{ij} + w^M_{ji}$ for all $i, j$,

or, more generally, if for every set $S$ with $\emptyset \ne S \ne V$ the resident flux into $S$
equals the mutant flux out of it,
$\sum_{i \notin S} \sum_{j \in S} w^R_{ij} = \sum_{i \notin S} \sum_{j \in S} w^M_{ji}$, then the
fixation probability from every mutant set $S$ is the Moran fixation probability from $|S|$
mutants (`Moran.moranFixation` at $r$, $n$ and $|S|$): $(1 - r^{-|S|}) / (1 - r^{-n})$ for
$r \ne 1$ and $|S| / n$ for $r = 1$. In particular the fixation probability of a single mutant
(`fixationProb`) is $(1 - 1/r) / (1 - 1/r^n)$ for $r \ne 1$ and $1/n$ for $r = 1$.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state, under conditions 1
and 2, that the fixation probability is $(1 - 1/r) / (1 - 1/r^n)$ (Theorem 9), and that the two
conditions are equivalent to the flux condition (Lemma 10). The statement for every mutant set $S$
and the case $r = 1$ are derived here.

## Sources

- T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 5, Theorem 9 and Lemma 10.
