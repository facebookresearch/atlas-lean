# Zero first-order fast periodic term for N = 2

This page concerns a structured population that switches periodically and fast between two environments. It asks how large the first correction is to the growth rate of the averaged matrix as the switching frequency $\omega$ tends to infinity.

**Model.** A structured population $x(t) \in \mathbb{R}^d_+$ (stages, patches or physiological states) follows

$$x'(t) = A_{\sigma(\omega t)}\, x(t),$$

where $A_1, \dots, A_N$ are $d \times d$ Metzler matrices (nonnegative off-diagonal entries) with $\sum_i A_i$ irreducible, and the environment $\sigma$ is *periodic* (period $1$, spending the fraction $\alpha_i$ of each period in state $i$, visiting $1, \dots, N$ in order). The parameter $\omega$ is the switching frequency. The growth rate is the Lyapunov exponent $\Lambda_p(\omega) = \lim_t \frac1t \log\|x(t)\|$. Let $\lambda(A)$ be the spectral abscissa (the largest real part of the eigenvalues of $A$), $\bar A = \sum_i \alpha_i A_i$, and $\bar x, \bar y$ the right and left Perron eigenvectors of $\bar A$, normalized by $\bar y^{\mathsf T}\bar x = 1$ and $\mathbf 1^{\mathsf T}\bar x = 1$, where $\mathbf 1$ is the vector of ones. Write $[A, B] = AB - BA$ for the commutator of two matrices, and let

$$c_{fp} = \bar y^{\mathsf T}\big(\tfrac12\sum_{i<j}\alpha_i\alpha_j[A_j, A_i]\big)\bar x$$

be the first-order fast periodic coefficient. The correction is $\Lambda_p(\omega) - \lambda(\bar A)$, the deviation of the growth rate from that of the averaged matrix in the fast limit $\omega \to \infty$.

**Proposition.** Assume $\bar A$ is irreducible, and let the switching be periodic and fast ($\omega \to \infty$). Then, for $N = 2$, $c_{fp} = 0$ and the correction is of order $\omega^{-2}$.

## Expansion

Fast switching averages the matrices, and in the periodic case the leading correction comes from commutators; periodic switching between two states does not inflate growth at first order.

## Sources

- Pierre Monmarché, Sebastian J. Schreiber and Édouard Strickler, "Impacts of Tempo and Mode of Environmental Fluctuations on Population Growth: Slow- and Fast-Limit Approximations of Lyapunov Exponents for Periodic and Random Environments", Bulletin of Mathematical Biology 87 (2025), 81, <https://doi.org/10.1007/s11538-025-01443-z>; numbering as in arXiv:2408.11179: Proposition 1.
