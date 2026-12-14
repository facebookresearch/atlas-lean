# Determinant bound for perturbed Gaussian mixtures

Let $d,n\geq1$ be integers, let $M_1,\ldots,M_n$ be positive-semidefinite real symmetric $d\times d$ matrices, and let $p=(p_1,\ldots,p_n)\in(0,\infty)^n$. Set $M_* = \sum_{j=1}^n p_jM_j$. Assume that $M_*$ is nonsingular and that $M_*-M_j$ is positive definite for every $j$.

For $\varepsilon>0$, let $\Omega_j,\mu_j,f_j$ be [perturbed Gaussian mixtures](perturbed-gaussian-mixtures.md) with matrices $M_j$ and perturbation bound $\varepsilon$. Here $\|\mu_j\|$ is total mass and $\det M_*$ is the determinant of $M_*$.

There are constants $\varepsilon_0>0$ and $C>0$, depending only on $p$ and $M_1,\ldots,M_n$, such that for $0<\varepsilon\leq\varepsilon_0$,

$$
\int_{\mathbb R^d}\prod_{j=1}^n f_j(1,x)^{p_j}\,dx
\leq (1+C\varepsilon)(\det M_*)^{-1/2}
\prod_{j=1}^n\|\mu_j\|^{p_j}.
$$

The integral uses Lebesgue measure. The hypotheses include zero measures and empty $\Omega_j$ with zero measures. The weights remain strictly positive, and zero $M_j$ are allowed only when all the stated matrix hypotheses hold.

## Depends on

- [Perturbed Gaussian mixtures](perturbed-gaussian-mixtures.md)

## Proof depends on

- [Approximate monotonicity of perturbed Gaussian mixtures](perturbed-gaussian-approximate-monotonicity.md)
- The source's Section 4 proof of the corollary, including the determinant factor.

## Expansion

State the proof steps establishing the determinant factor and the total-mass bound in the Section 4 corollary. Resolve the proof dependencies of approximate monotonicity and audit the corollary's proof for additional citations.

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, corollary following the approximate monotonicity proposition. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
