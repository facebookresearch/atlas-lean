# Lande's equilibrium G-matrix under pleiotropic mutation

Under multivariate Gaussian stabilizing selection and pleiotropic mutation, the equilibrium additive covariance matrix solves a matrix quadratic equation generalizing the univariate continuum-of-alleles variance.

Let $k$ characters be controlled by $n$ loci under the Gaussian continuum-of-alleles approximation, with per-locus mutational covariance matrix $M$ positive semidefinite per generation, environmental covariance $E$, Gaussian fitness $\exp(-\tfrac12 z^\top\Omega^{-1}z)$ with $\Omega$ positive definite, weak selection and linkage equilibrium.

**Theorem (Lande, 1980).** Under the hypotheses above the equilibrium additive covariance matrix $G$ satisfies

$$
G\,(\Omega+E)^{-1}\,G=2n\,M.
$$

For $k=1$ this gives $V_G=\sqrt{2n\mu\alpha^2V_s}$ with $V_s=\omega^2+V_E$; genetic correlations arise from pleiotropic mutation and correlational selection.

## Depends on

None.

## Proof depends on

- [Lande's equilibrium genetic variance under mutation and stabilizing selection with linked loci](../../continuum-of-alleles-model-of-mutation-and-stabi/lande-equilibrium-variance-with-linked-loci.md)
- [Lande's multivariate response, genetic-covariance form](../../lande-s-selection-gradient/selected-shift-breeding-eq-genetic-cov.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multivariate Gaussian selection and pleiotropic mutation.
2. Moment recursion for G under weak selection.
3. Matrix-square-root equilibrium and univariate reduction.

## Sources

- [R. Lande, *The genetic covariance between characters maintained by pleiotropic mutations*, Genetics 94 (1980), 203-215](https://doi.org/10.1093/genetics/94.1.203)
