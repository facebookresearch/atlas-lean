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

- The source's Section 4 proof of the approximate monotonicity proposition.

## Expansion

State the proof steps of the Section 4 proposition as result pages and audit its proof for cited dependencies. Section 4 describes its result as a perturbed version of the Section 3 unperturbed monotonicity proposition; if that proposition is used in the proof, state it on a result page. The statement of approximate monotonicity alone does not supply the proof chain.

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, proposition on approximate monotonicity, strict positive-definite gap hypothesis and $O(\varepsilon)$ convention. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
