# Variational Bound for Coulomb-Metric Density Fitting

Fitting a density in the Coulomb metric makes the robust energy $2J[\rho,\tilde\rho]-J[\tilde\rho,\tilde\rho]$ a lower bound for $J[\rho,\rho]$ whose error is exactly the Coulomb self-energy of the fitting error, and the optimal fit satisfies $J[\rho_{\mathrm{fit}},\rho_{\mathrm{fit}}]\le J[\rho,\rho]$.

For real-valued $f,g\in L^{6/5}(\mathbb{R}^3)$ define the Coulomb bilinear form

$$
J[f,g]=\int_{\mathbb{R}^3}\int_{\mathbb{R}^3}\frac{f(x)\,g(y)}{|x-y|}\,dx\,dy ,
$$

which is finite by the Hardy-Littlewood-Sobolev inequality, symmetric, and positive definite: $J[f,f]=4\pi\int|\hat f(k)|^2|k|^{-2}\,dk/(2\pi)^3>0$ for $f\ne0$. Let $\rho\in L^{6/5}(\mathbb{R}^3)$ and let $\chi_1,\dots,\chi_M\in L^{6/5}(\mathbb{R}^3)$ be linearly independent auxiliary functions, with Gram matrix $G_{jk}=J[\chi_j,\chi_k]$.

(i) Robust identity. For every $\tilde\rho\in L^{6/5}(\mathbb{R}^3)$,

$$
J[\rho,\rho]-\bigl(2J[\rho,\tilde\rho]-J[\tilde\rho,\tilde\rho]\bigr)=J[\rho-\tilde\rho,\rho-\tilde\rho]\ge0 ,
$$

so the robust energy never exceeds the exact one and its error is quadratic in $\rho-\tilde\rho$. More generally, for $\rho_1,\rho_2$ with approximations $\tilde\rho_1,\tilde\rho_2$, one has $J[\rho_1,\rho_2]-(J[\rho_1,\tilde\rho_2]+J[\tilde\rho_1,\rho_2]-J[\tilde\rho_1,\tilde\rho_2])=J[\rho_1-\tilde\rho_1,\rho_2-\tilde\rho_2]$, whose absolute value is at most $J[\rho_1-\tilde\rho_1,\rho_1-\tilde\rho_1]^{1/2}J[\rho_2-\tilde\rho_2,\rho_2-\tilde\rho_2]^{1/2}$.

(ii) Coulomb-metric fit. $G$ is positive definite, and the unique minimizer of $c\mapsto J[\rho-\sum_kc_k\chi_k,\rho-\sum_kc_k\chi_k]$ over $c\in\mathbb{R}^M$ is $c=G^{-1}b$ with $b_j=J[\chi_j,\rho]$. With $\rho_{\mathrm{fit}}=\sum_kc_k\chi_k$ one has $J[\rho_{\mathrm{fit}},\rho_{\mathrm{fit}}]=J[\rho,\rho_{\mathrm{fit}}]$, the robust energy equals $J[\rho_{\mathrm{fit}},\rho_{\mathrm{fit}}]$, and

$$
J[\rho_{\mathrm{fit}},\rho_{\mathrm{fit}}]=J[\rho,\rho]-J[\rho-\rho_{\mathrm{fit}},\rho-\rho_{\mathrm{fit}}]\le J[\rho,\rho].
$$

## Context

This is why Coulomb-metric resolution-of-the-identity approximations are stable and systematically bounded in Hartree-Fock, DFT and correlated methods. The fitted Coulomb energy errs on the low side by an amount second order in the fitting error.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) is the expansion of the nonnegative quadratic form $J[\rho-\tilde\rho,\rho-\tilde\rho]$ by bilinearity and symmetry, and the two-density version is the same polarization identity followed by the Cauchy-Schwarz inequality for the positive semidefinite form $J$. Part (ii) is orthogonal projection in the inner product $J$: the normal equations say $\rho-\rho_{\mathrm{fit}}$ is $J$-orthogonal to every $\chi_j$, hence to $\rho_{\mathrm{fit}}$, and Pythagoras gives the bound. Prerequisites are the Hardy-Littlewood-Sobolev inequality (finiteness), the Fourier representation of the Coulomb kernel (positive definiteness), and finite-dimensional least squares in a real inner-product space.

## Sources

- B. I. Dunlap, J. W. D. Connolly and J. R. Sabin, On some approximations in applications of X alpha theory, J. Chem. Phys. 71 (1979) 3396-3402. [doi:10.1063/1.438728](https://doi.org/10.1063/1.438728)
