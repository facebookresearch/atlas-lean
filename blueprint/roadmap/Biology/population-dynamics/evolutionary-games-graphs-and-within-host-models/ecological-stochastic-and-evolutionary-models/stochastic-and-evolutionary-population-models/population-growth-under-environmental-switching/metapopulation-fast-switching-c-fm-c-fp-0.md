# Metapopulation fast switching: c_fM > c_fp = 0

This page concerns a metapopulation spread over patches linked by fixed dispersal, whose patch growth rates switch between environments. It compares the first corrections to the metapopulation's growth rate under fast periodic switching and under fast random (Markovian) switching.

**Model.** A metapopulation $x(t) \in \mathbb{R}^d_+$ (densities in $d$ patches) follows

$$x'(t) = A_{\sigma(\omega t)}\, x(t), \qquad A_\sigma = R_\sigma + L.$$

In each environment $\sigma \in \{1, \dots, N\}$, $R_\sigma$ is the diagonal matrix of per-capita growth rates of the patches. The matrix $L$ is a fixed dispersal matrix with nonnegative off-diagonal entries, so each $A_\sigma$ is a $d \times d$ Metzler matrix. Write $I$ for the identity matrix. The diagonal growth rates $R_\sigma$ are called *not all equal* when some difference $R_i - R_j$ is not a multiple of $I$; growth rates that differ between environments only by the same shift in every patch count as equal.

The environment $\sigma$ takes one of two forms:

- *Periodic*: it has period $1$, spends the fraction $\alpha_i$ of each period in state $i$, and visits $1, \dots, N$ in order.
- *Markovian*: it is a continuous-time chain with irreducible rates $\xi_{ij}$ and stationary law $\alpha$, rescaled so that $\max_j \sum_{i \ne j}\xi_{ij} = 1$. Its jump matrix $Q$ has entries $q_{ij} = \xi_{ij}$ for $i \ne j$ and $q_{ii} = 1 - \sum_{j\ne i} q_{ij}$.

The parameter $\omega$ is the switching frequency. The growth rate is the Lyapunov exponent $\Lambda(\omega) = \lim_t \frac1t \log\|x(t)\|$, written $\Lambda_p$ in the periodic case and $\Lambda_M$ in the Markovian case.

Let $\lambda(A)$ be the spectral abscissa (the largest real part of the eigenvalues of $A$), and let $\bar A = \sum_i \alpha_i A_i$. Let $\bar x, \bar y$ be the right and left Perron eigenvectors of $\bar A$, normalized by $\bar y^{\mathsf T}\bar x = 1$ and $\mathbf 1^{\mathsf T}\bar x = 1$, where $\mathbf 1$ is the vector of ones. Write $[A, B] = AB - BA$ for the commutator of two matrices. Write $(Q-I)^{-1}$ for the group inverse of the singular matrix $Q-I$, which is the unique $X$ with $(Q-I)X(Q-I)=Q-I$, $X(Q-I)X=X$ and $X(Q-I)=(Q-I)X$, and $(Q-I)^{-1}_{ij}$ for its $(i,j)$ entry.

The first-order fast-switching coefficients are the coefficients of $\omega^{-1}$ in the fast limit $\omega \to \infty$:

$$c_{fp} = \bar y^{\mathsf T}\big(\tfrac12\sum_{i<j}\alpha_i\alpha_j[A_j, A_i]\big)\bar x \quad \text{(periodic)},$$

$$c_{fM} = \bar y^{\mathsf T}\big(\sum_{i,j}\alpha_i (Q - I)^{-1}_{ij} A_j(\bar x\bar y^{\mathsf T} - I)A_i\big)\bar x \quad \text{(Markovian)}.$$

**Theorem.** For patch dynamics $A_\sigma = R_\sigma + L$ with diagonal growth rates $R_\sigma$ not all equal and irreducible dispersal matrix $L$: in the fast limit $c_{fM} > c_{fp} = 0$.

## Expansion

Fast switching averages the matrices instead of their growth rates. The leading correction comes from commutators in the periodic case and from the variance of the environment-specific growth along the averaged eigenvector in the Markovian case. Random fast switching therefore inflates growth when patch growth rates differ, while periodic switching does not at first order.

## Sources

- Pierre Monmarché, Sebastian J. Schreiber and Édouard Strickler, "Impacts of Tempo and Mode of Environmental Fluctuations on Population Growth: Slow- and Fast-Limit Approximations of Lyapunov Exponents for Periodic and Random Environments", Bulletin of Mathematical Biology 87 (2025), 81, <https://doi.org/10.1007/s11538-025-01443-z>; numbering as in arXiv:2408.11179: Theorem 3.
