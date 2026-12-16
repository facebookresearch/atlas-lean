# The two conditions of the generalized isothermal theorem as fluxes

For row-stochastic
weight matrices $W_R$ and $W_M$ on a finite vertex set $V$:
1. if $W_M$ is doubly stochastic and $w^R_{ij} + w^R_{ji} = w^M_{ij} + w^M_{ji}$ for all $i, j$,
   then for every set $S$ the resident flux into $S$ equals the mutant flux out of it:
   $\sum_{i \notin S} \sum_{j \in S} w^R_{ij} = \sum_{i \notin S} \sum_{j \in S} w^M_{ji}$;
2. when one of the two matrices has a zero diagonal ($w^R_{ii} = 0$ for every $i$, or
   $w^M_{ii} = 0$ for every $i$), this flux condition for every $S$ with $\emptyset \ne S \ne V$
   holds exactly when both conditions of the theorem hold: $W_R$ and $W_M$ are doubly
   stochastic, $\sum_{j \ne i} w^R_{ji} = \sum_{j \ne i} w^M_{ji} = 1$ for every $i$, and
   $w^R_{ij} + w^R_{ji} = w^M_{ij} + w^M_{ji}$ for all $i, j$.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state that the two
conditions are equivalent to the flux condition (Lemma 10).

## Sources

- T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 5, Lemma 10.
