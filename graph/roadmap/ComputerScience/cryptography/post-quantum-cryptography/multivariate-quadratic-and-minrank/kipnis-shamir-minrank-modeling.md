# Kipnis–Shamir algebraic modeling of MinRank

A matrix $M(x) \in \mathbb{F}_q^{m \times n}$ has rank at most $r$ if and only if its right kernel contains an $(n - r)$-dimensional subspace, yielding $m(n - r)$ bilinear equations $M(x) K = 0$ in the pencil variables $x$ and kernel variables $K$.

Let $\mathbb{F}_q$ be a finite field, $m, n, k \ge 1$, $0 \le r < \min(m, n)$, and let $M(x) = M_0 + \sum_{i=1}^k x_i M_i$ (or $\sum_{i=1}^k x_i M_i$ in the homogeneous case with one nonzero coordinate normalized to $x_1 = 1$) be an $m \times n$ matrix pencil over $\mathbb{F}_q$.

**Theorem (Kipnis–Shamir, 1999; Faugère–Levy-dit-Vehel–Perret, 2008).**

1. For any $x \in \mathbb{F}_q^k$, $\operatorname{rank}(M(x)) \le r$ holds if and only if there exists a matrix $K \in \mathbb{F}_q^{n \times (n - r)}$ of full column rank $n - r$ such that

$$
M(x) K = 0_{m \times (n - r)}.
$$

2. Whenever the last $n - r$ rows of a right-kernel basis matrix are nonsingular (which holds after an appropriate column permutation, or generically without permuting), $K$ may be normalized to echelon form

$$
K = \begin{pmatrix} K' \\ I_{n - r} \end{pmatrix}, \qquad K' \in \mathbb{F}_q^{r \times (n - r)},
$$

producing $m(n - r)$ bilinear quadratic equations in the $k + r(n - r)$ unknowns $(x, K')$, each linear in $x$ and linear in the entries of $K'$. Solving this system by Gröbner-basis computation yields every solution $x$ whose right kernel admits that column-echelon support.

## Proof sketch

By the rank-nullity theorem, $\operatorname{rank}(M(x)) \le r$ iff $\dim \ker(M(x)) \ge n - r$, iff $\ker(M(x))$ contains $n - r$ linearly independent column vectors forming a full-rank $n \times (n - r)$ matrix $K$ with $M(x) K = 0$. Any full-column-rank matrix $K$ has an invertible $(n - r) \times (n - r)$ submatrix; right-multiplying by its inverse normalizes those $n - r$ rows to $I_{n - r}$ without changing $\operatorname{col}(K) \subseteq \ker(M(x))$, leaving $r(n - r)$ free variables in $K'$ and $m(n - r)$ scalar entries in $M(x) K = 0$.

## Depends on

- [The MinRank problem over a finite field](minrank-problem.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

- [The MinRank problem over a finite field](minrank-problem.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- A. Kipnis and A. Shamir, "Cryptanalysis of the HFE Public Key Cryptosystem by Relinearization", *CRYPTO 1999*, LNCS 1666, Springer, 1999, Section 3 ([DOI 10.1007/3-540-48405-1_2](https://doi.org/10.1007/3-540-48405-1_2)).
- J.-C. Faugère, F. Levy-dit-Vehel, and L. Perret, "Cryptanalysis of MinRank", *CRYPTO 2008*, LNCS 5157, Springer, 2008, Sections 3–4 ([DOI 10.1007/978-3-540-85174-5_16](https://doi.org/10.1007/978-3-540-85174-5_16)).
