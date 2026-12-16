# An upper bound on the fixation probability

Let $W_R$ and $W_M$ be row-stochastic weight
matrices on a finite nonempty vertex set $V$ of size $n$, with $w^R_{ii} = 0$ for every $i$, and
let $r > 0$. Then the fixation probability from a single mutant at $v$ is at most
$r / (d_v + r)$, where $d_v = \sum_i w^R_{iv}$, and the fixation probability of a single mutant
(`fixationProb`) is at most $1 - 1/(r + n)$.

Source's version: Melissourgos, Nikoletseas, Raptopoulos and Spirakis state the bound
$1 - 1/(r + n)$ for any pair of directed graphs (Theorem 8). The bound $r / (d_v + r)$ from a
single vertex is derived here.

## Sources

- T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 5, Theorem 8.
