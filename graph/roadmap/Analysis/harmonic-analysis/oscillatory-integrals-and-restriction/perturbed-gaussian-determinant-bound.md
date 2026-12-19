# Determinant bound for perturbed Gaussian mixtures

Let $d,n\geq1$ be integers, let $M_1,\ldots,M_n$ be positive-semidefinite real symmetric $d\times d$ matrices, and let $p=(p_1,\ldots,p_n)\in(0,\infty)^n$. Set $M_* = \sum_{j=1}^n p_jM_j$. Assume that $M_*$ is nonsingular and that $M_*-M_j$ is positive definite for every $j$.

For $\varepsilon>0$, let $\Omega_j,\mu_j,f_j$ be [perturbed Gaussian mixtures](perturbed-gaussian-mixtures.md) with matrices $M_j$ and perturbation bound $\varepsilon$. Here $\|\mu_j\|$ is total mass and $\det M_*$ is the determinant of $M_*$.

There are constants $\varepsilon_0>0$ and $C>0$, depending only on $p$ and $M_1,\ldots,M_n$, such that for $0<\varepsilon\leq\varepsilon_0$,

$$
\int_{\mathbb R^d}\prod_{j=1}^n f_j(1,x)^{p_j}\,dx
\leq (1+C\varepsilon)(\det M_*)^{-1/2}
\prod_{j=1}^n\|\mu_j\|^{p_j}.
$$

The integral uses Lebesgue measure. The weights remain strictly positive.

## Depends on

- [Perturbed Gaussian mixtures](perturbed-gaussian-mixtures.md)

## Proof depends on

- [Approximate monotonicity of perturbed Gaussian mixtures](perturbed-gaussian-approximate-monotonicity.md)
- [Time-zero Gaussian envelope for perturbed mixtures](perturbed-gaussian-time-zero-envelope.md)

## Expansion

The time-zero Gaussian envelope gives the pointwise bound (24) in the proof of Corollary 4.2 (Section 4, p. 277), whose integral supplies the determinant factor. The remaining time-one step uses the approximate-monotonicity comparison of Proposition 4.1 (Section 4, pp. 276–277).

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, corollary following the approximate monotonicity proposition. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
