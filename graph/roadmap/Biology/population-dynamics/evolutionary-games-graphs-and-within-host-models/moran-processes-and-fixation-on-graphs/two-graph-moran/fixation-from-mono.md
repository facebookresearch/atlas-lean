# Monotonicity of the fixation probability

Let $W_R$ and $W_M$ be row-stochastic weight
matrices on a finite nonempty vertex set $V$, with $W_M$ irreducible (for all $i, j$ some power has
$(W_M^k)_{ij} > 0$). If $0 < r \le r'$ and $S \subseteq S'$, then the fixation probability from $S$
with mutant fitness $r$ is at most the fixation probability from $S'$ with mutant fitness $r'$. In
particular the fixation probability of a single mutant (`fixationProb`) is monotone in $r$, and
the fixation probability from a set is monotone in the set.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state this for any pair of
digraphs (Theorem 5 and Corollaries 6 and 7), crediting Theorem 6 and Corollaries 7 and 8 of Díaz,
Goldberg, Richerby and Serna, which state it for one graph.

## Sources

- T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 5, Theorem 5 and Corollaries 6 and 7; J. Díaz, L. A. Goldberg, D. Richerby and M. Serna, "Absorption time of the Moran process", Random Structures Algorithms 49 (2016) 137–159, Theorem 6.
