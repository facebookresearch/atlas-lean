# The MinRank problem over a finite field

We define the MinRank problem over a finite field $\mathbb{F}_q$ as deciding existence of or finding coefficients $(x_1, \dots, x_k) \in \mathbb{F}_q^k$ (nonzero in the homogeneous form) such that a linear combination of given matrices $M_0, M_1, \dots, M_k \in \mathbb{F}_q^{m \times n}$ has rank at most $r$.

Let $\mathbb{F}_q$ be a finite field and let $m, n, k \ge 1$ and $0 \le r < \min(m, n)$ be integers.

1. **Homogeneous $\mathrm{MinRank}(q, m, n, k, r)$:** Given $k$ matrices $M_1, \dots, M_k \in \mathbb{F}_q^{m \times n}$, decide whether there exists a nonzero vector $(x_1, \dots, x_k) \in \mathbb{F}_q^k \setminus \{0\}$ such that

$$
\operatorname{rank}\!\left(\sum_{i=1}^k x_i M_i\right) \le r,
$$

and in the search version output such a vector.
2. **Inhomogeneous $\mathrm{MinRank}(q, m, n, k, r)$:** Given $M_0, M_1, \dots, M_k \in \mathbb{F}_q^{m \times n}$, decide whether there exists $(x_1, \dots, x_k) \in \mathbb{F}_q^k$ such that $\operatorname{rank}(M_0 + \sum_{i=1}^k x_i M_i) \le r$.

Equivalently, $\operatorname{rank}(M(x)) \le r$ holds if and only if every $(r + 1) \times (r + 1)$ minor of the linear matrix pencil $M(x)$ vanishes, which embeds $\mathrm{MinRank}$ into the zero locus of a determinantal ideal in $\mathbb{F}_q[x_1, \dots, x_k]$.

## Depends on

- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Proof depends on

None.

## Sources

- J. F. Buss, G. S. Frandsen, and J. O. Shallit, "The Computational Complexity of Some Problems of Linear Algebra", *Journal of Computer and System Sciences* 58(3), 1999, Section 3 ([DOI 10.1006/jcss.1998.1608](https://doi.org/10.1006/jcss.1998.1608)).
- J.-C. Faugère, F. Levy-dit-Vehel, and L. Perret, "Cryptanalysis of MinRank", *CRYPTO 2008*, LNCS 5157, Springer, 2008, Section 2 ([DOI 10.1007/978-3-540-85174-5_16](https://doi.org/10.1007/978-3-540-85174-5_16)).
