# Hill–Longini critical vaccination fraction for heterogeneous epidemic models

In multigroup epidemics with next-generation matrix $K$, vaccination profiles $v$ achieve herd immunity exactly when $\rho(K\operatorname{diag}(1-v))\le 1$; this critical surface bounds a convex set for rank-one mixing, where minimal coverage targets the groups with the largest transmission contributions.

Let $K=(k_{ij})\ge 0$ be an irreducible $m\times m$ next-generation matrix with $R_0=\rho(K)>1$, let $v\in[0,1]^m$ be the vaccinated fractions of groups of relative sizes $\pi_i>0$ with a perfect vaccine, and let $K(v)=K\operatorname{diag}(1-v)$ be the post-vaccination next-generation matrix.

**Theorem (Hill and Longini, 2003).** Under the hypotheses above, the post-vaccination reproduction number $\rho(K(v))$ is continuous and nonincreasing in each $v_i$, the critical vaccination set is $\{v:\rho(K(v))=1\}$, and for rank-one $K=ab^T$ with $a,b>0$

$$
\rho\bigl(K(v)\bigr)=\sum_{i=1}^{m}a_ib_i(1-v_i),
$$

so the critical set is a hyperplane section of the cube, the herd-immunity region is convex, and minimizing total coverage $\sum_i\pi_iv_i$ subject to $\rho\le 1$ vaccinates fully the groups with largest $a_ib_i/\pi_i$ first; uniform coverage $1-1/R_0$ is optimal only when $a_ib_i/\pi_i$ is constant.

## Depends on

None.

## Proof depends on

- [Perron root of an irreducible Metzler matrix](../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/exists-perron.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Post-vaccination next-generation matrix and monotonicity of its spectral radius.
2. Critical vaccination surface and its geometry.
3. Explicit solution for rank-one mixing and optimal allocation of coverage.

## Sources

- [A. N. Hill and I. M. Longini Jr., *The critical vaccination fraction for heterogeneous epidemic models*, Mathematical Biosciences 181 (2003), 85-106](https://doi.org/10.1016/S0025-5564(02)00129-3)
