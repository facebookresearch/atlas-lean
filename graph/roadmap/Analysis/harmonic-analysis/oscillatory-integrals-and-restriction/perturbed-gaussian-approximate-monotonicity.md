# Approximate monotonicity of perturbed Gaussian mixtures

Let $d,n\geq1$ be integers and let $M_1,\ldots,M_n$ be positive-semidefinite real symmetric $d\times d$ matrices. Let $p=(p_1,\ldots,p_n)\in(0,\infty)^n$ and put

$$
M_* = \sum_{j=1}^n p_jM_j.
$$

Assume that $M_*$ is nonsingular and that, for every $1\leq j\leq n$,

$$
M_*>_{\mathrm{pd}}M_j,
$$

meaning that $M_*-M_j$ is positive definite. For $\varepsilon>0$, let $\Omega_j,\mu_j,f_j$ be [perturbed Gaussian mixtures](perturbed-gaussian-mixtures.md) with these matrices and perturbation bound $\varepsilon$.

There are constants $\varepsilon_0>0$ and $C>0$, depending only on $p$ and $M_1,\ldots,M_n$, such that, if $0<\varepsilon\leq\varepsilon_0$, then for every $t\geq0$,

$$
\int_{\mathbb R^d}\prod_{j=1}^n f_j(t,x)^{p_j}\,dx
\leq (1+C\varepsilon)
\int_{\mathbb R^d}\prod_{j=1}^n f_j(0,x)^{p_j}\,dx.
$$

The integrals use Lebesgue measure. Zero measures and empty $\Omega_j$ are permitted as in the definition. All weights are strictly positive. Zero $M_j$ are permitted only subject to the nonsingularity and strict-gap hypotheses above.

## Depends on

- [Perturbed Gaussian mixtures](perturbed-gaussian-mixtures.md)

## Proof depends on

- [Comparison of determinant-weighted and ordinary Gaussian mixture mass](determinant-weighted-gaussian-mass-comparison.md)
- [Moment polynomial for the determinant-weighted Gaussian variance](determinant-weighted-gaussian-variance-moment-polynomial.md)
- [Nonnegativity of the centered perturbed Gaussian variance polynomial](centered-perturbed-gaussian-variance-nonnegativity.md)

## Expansion

Write $Q_p(t)=\int_{\mathbb R^d}\prod_{j=1}^n f_j(t,x)^{p_j}\,dx$. If some $\mu_j$ is zero, both sides of the bound vanish. For nonzero measures the determinant-weighted mass differs from $\det(M_*)\,Q_p(t)$ by $O(\varepsilon)\,Q_p(t)$, and the expectation of the determinant times the variance is a polynomial in finitely many moments. The frozen-matrix formula and a common velocity shift give the sign of this polynomial under the strict gaps. The remaining step is the differential identity for the weighted mass, including its extension from integer multiplicities to positive real exponents in (35) by Appendix Lemma 8.2.

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, proposition on approximate monotonicity, strict positive-definite gap hypothesis and $O(\varepsilon)$ convention. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
