# TICA as Optimal Linear Variational Estimator of Slow Processes

For reversible dynamics, time-lagged independent component analysis solves $C(\tau)u=\lambda C(0)u$ for mean-free features, its components are the optimal linear approximations of the slow transfer-operator eigenfunctions in the variational sense, and its eigenvalues bound the true nontrivial eigenvalues from below.

Keep the setting of [Variational Principle for Conformation Dynamics](variational-principle-conformation-dynamics.md): a stationary reversible Markov process with law $\mu$, self-adjoint transfer operator $T_\tau$ on $L^2(\mu)$ with spectrum in $[0,1]$, and isolated top eigenvalues $1=\lambda_1>\lambda_2\ge\dots\ge\lambda_{m}$. Let $\phi=(\phi_1,\dots,\phi_n)$ be features in $L^2(\mu)$ that are mean-free, $\mathbb E_\mu\phi_i=0$, and linearly independent, and set

$$
C(0)=\mathbb E[\phi(X_0)\phi(X_0)^{\mathsf T}],\qquad C(\tau)=\mathbb E[\phi(X_0)\phi(X_\tau)^{\mathsf T}] .
$$

Then $C(0)$ is symmetric positive definite and, by reversibility, $C(\tau)$ is symmetric. Let $\hat\lambda_1\ge\dots\ge\hat\lambda_n$ and $C(0)$-orthonormal $u_1,\dots,u_n$ solve $C(\tau)u_i=\hat\lambda_iC(0)u_i$, and let $f_i=u_i\cdot\phi$.

(i) The $f_i$ are $\mu$-orthonormal, and for each $k\le n$ the family $f_1,\dots,f_k$ maximizes $\sum_{i=1}^k\langle g_i,T_\tau g_i\rangle_\mu$ over all $\mu$-orthonormal $g_1,\dots,g_k\in\mathrm{span}(\phi_1,\dots,\phi_n)$, with maximum $\sum_{i=1}^k\hat\lambda_i$.

(ii) $\hat\lambda_i\le\lambda_{i+1}$ for all $i\le\min(n,m-1)$, and $\sum_{i=1}^k\hat\lambda_i\le\sum_{i=2}^{k+1}\lambda_i$ for $k\le\min(n,m-1)$.

(iii) If $\mathrm{span}(\phi)$ contains $\psi_2,\dots,\psi_{k+1}$, eigenfunctions for $\lambda_2,\dots,\lambda_{k+1}$, then $\hat\lambda_i=\lambda_{i+1}$ for $i\le k$.

## Context

Time-lagged independent component analysis is the standard linear method for finding slow collective variables in molecular simulation, used for dimension reduction before building kinetic models. The variational interpretation explains why it finds the best linear slow coordinates and why its timescales are systematically underestimated.

## Depends on

- [Variational Principle for Conformation Dynamics](variational-principle-conformation-dynamics.md)

## Proof depends on

- [Variational Principle for Conformation Dynamics](variational-principle-conformation-dynamics.md)

## Expansion

Stationarity gives $\langle a\cdot\phi,T_\tau(b\cdot\phi)\rangle_\mu=a^{\mathsf T}C(\tau)b$ and $\langle a\cdot\phi,b\cdot\phi\rangle_\mu=a^{\mathsf T}C(0)b$, and reversibility makes $C(\tau)$ symmetric. Hence the generalized eigenproblem is the Rayleigh-Ritz problem for $T_\tau$ on $V=\mathrm{span}(\phi)$, and (i) is Ky Fan's principle for the compressed operator. Since the features are mean-free, $V$ lies in the orthogonal complement of the constants, which is invariant under $T_\tau$ with top eigenvalues $\lambda_2\ge\lambda_3\ge\dots$; applying the variational principle and Courant-Fischer on that complement gives (ii), and (iii) holds because the Ritz values coincide with true eigenvalues on an invariant subspace. Prerequisites: covariance identities for stationary processes, the Rayleigh-Ritz method in Hilbert space, and restriction of self-adjoint operators to invariant subspaces.

## Sources

- G. Perez-Hernandez, F. Paul, T. Giorgino, G. De Fabritiis, F. Noe, Identification of slow molecular order parameters for Markov model construction, J. Chem. Phys. 139 (2013) 015102. [doi:10.1063/1.4811489](https://doi.org/10.1063/1.4811489)
- L. Molgedey, H. G. Schuster, Separation of a mixture of independent signals using time delayed correlations, Phys. Rev. Lett. 72 (1994) 3634-3637. [doi:10.1103/PhysRevLett.72.3634](https://doi.org/10.1103/PhysRevLett.72.3634)
