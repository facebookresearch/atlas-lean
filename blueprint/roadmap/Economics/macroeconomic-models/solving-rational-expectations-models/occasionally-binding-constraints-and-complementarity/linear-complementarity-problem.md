# Linear complementarity problem

Let $T \ge 1$, $q \in \mathbb{R}^T$ and $M \in \mathbb{R}^{T\times T}$. Inequalities between vectors are entrywise.

- **LCP** (the source's Definition 2). $y \in \mathbb{R}^T$ *solves the LCP* $(q, M)$ if and only if $y \ge 0$, $q + My \ge 0$ and $y'(q + My) = 0$.
- **Feasibility** (Definition 6, first part). $y \in \mathbb{R}^T$ is *feasible* for the LCP $(q, M)$ if and only if $y \ge 0$ and $q + My \ge 0$.
- **P-matrix** (Definition 4, first form). $M$ is a *P-matrix* if and only if for every $z \in \mathbb{R}^T$ with $z \ne 0$ there is
    $t \in \{1, \dots, T\}$ with $z_t(Mz)_t > 0$.

- **S-matrix** (Definition 5). $M$ is an *S-matrix* if there is $y \in \mathbb{R}^T$ with $y > 0$ and $My \gg 0$.

In the S-matrix condition, $My \gg 0$ is read as every entry of $My$ being positive, and $y > 0$ as $y \ge 0$ with $y \ne 0$ (with $My \gg 0$, $y \ne 0$
holds automatically).

The source also states that a matrix is a P-matrix if and only if all of its principal sub-matrices have positive determinants, and that all
P-matrices are S-matrices, citing Cottle, Pang and Stone; these characterizations are not stated here.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author's accepted manuscript, Definitions 2, 4, 5 and 6 (manuscript pp.15, 18 and 25).
