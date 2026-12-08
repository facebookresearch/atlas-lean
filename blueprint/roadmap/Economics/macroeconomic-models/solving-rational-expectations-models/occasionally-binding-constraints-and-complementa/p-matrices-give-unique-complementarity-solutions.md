# P-matrices give unique complementarity solutions

Let $T \ge 1$ and $M \in \mathbb{R}^{T\times T}$. The [linear complementarity problem](linear-complementarity-problem.md) $(q, M)$ has a unique solution for
every $q \in \mathbb{R}^T$ if and only if $M$ is a P-matrix. If $M$ is not a P-matrix, then for some $q$ the LCP $(q, M)$ has multiple solutions.

Here a P-matrix is as on the linked page: for every $z \ne 0$ there is $t$ with $z_t(Mz)_t > 0$.

The source states this as Theorem 2 of the main text, citing Samelson, Thrall and Wesler (1958) and Cottle, Pang and Stone.

## Depends on

- [Linear complementarity problem](linear-complementarity-problem.md)

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author's accepted manuscript, Definition 4 (manuscript p.18) and Theorem 2 with the argument after it (manuscript p.19).
