# Kirkpatrick-Heckman response of infinite-dimensional characters

For traits that are functions, such as growth trajectories, the change in the mean function is an integral of the additive covariance function against the selection gradient function.

Let $z(t)$, $t\in[0,T]$, be a function-valued trait with additive genetic covariance function $G(s,t)$ continuous, symmetric and positive semidefinite on $[0,T]^2$, and let $\beta\in L^2[0,T]$ be the selection gradient function under the multivariate-normal infinitesimal limit.

**Theorem (Kirkpatrick and Heckman, 1989).** Under the hypotheses above the response of the mean function is

$$
\Delta\bar z(t)=\int_0^T G(t,s)\,\beta(s)\,ds,\qquad G(s,t)=\sum_{k\ge1}\lambda_k\,\phi_k(s)\phi_k(t),
$$

where $(\lambda_k,\phi_k)$ are the eigenpairs of the integral operator with kernel $G$; selection gradients orthogonal to every $\phi_k$ with $\lambda_k>0$ produce no response.

## Depends on

None.

## Proof depends on

- [Lande's multivariate response, genetic-covariance form](../../lande-s-selection-gradient/selected-shift-breeding-eq-genetic-cov.md)
- [Lande's equation for multivariate traits](../../lande-s-selection-gradient/selection-differential-mv-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Covariance functions as kernels of integral operators.
2. Infinite-dimensional Lande equation.
3. Spectral decomposition and constraints on response.

## Sources

- [M. Kirkpatrick and N. Heckman, *A quantitative genetic model for growth, shape, reaction norms, and other infinite-dimensional characters*, Journal of Mathematical Biology 27 (1989), 429-450](https://doi.org/10.1007/BF00290638)
