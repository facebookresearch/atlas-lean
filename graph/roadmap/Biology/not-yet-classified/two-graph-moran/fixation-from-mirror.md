# Exchanging residents and mutants

Let $W_R$ and $W_M$ be row-stochastic weight matrices on
a finite nonempty vertex set $V$, with $W_M$ irreducible (for all $i, j$ some power has
$(W_M^k)_{ij} > 0$), and let $r > 0$. Then:
1. for every set $S$, the fixation probability from $S$ with resident graph $W_R$, mutant graph
   $W_M$ and mutant fitness $r$ is $1 - f$, where $f$ is the fixation probability from the
   complement $V \setminus S$ with resident graph $W_M$, mutant graph $W_R$ and mutant fitness
   $1/r$;
2. if $W_R$ is irreducible too and $V$ has at least two vertices, the fixation probabilities of
   a single mutant satisfy $f(W_R, W_M; r) \le 1 - f(W_M, W_R; 1/r)$.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state both for strongly
connected directed graphs (Claim 13 and Lemma 12).

## Sources

- T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 6, Lemma 12 and Claim 13.
