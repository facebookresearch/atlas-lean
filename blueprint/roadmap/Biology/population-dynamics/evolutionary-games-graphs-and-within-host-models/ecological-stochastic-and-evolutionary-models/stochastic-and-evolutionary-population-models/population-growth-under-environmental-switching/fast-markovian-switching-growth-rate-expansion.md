# Fast Markovian switching growth-rate expansion

This page concerns a structured population whose demographic matrix switches among $N$ environments as a continuous-time Markov chain run at frequency $\omega$. It asks how the long-term growth rate behaves to first order in $\omega^{-1}$ when the switching is very fast ($\omega \to \infty$).

**Model.** A structured population $x(t) \in \mathbb{R}^d_+$ (stages, patches or physiological states) follows

$$x'(t) = A_{\sigma(\omega t)}\, x(t),$$

where $A_1, \dots, A_N$ are $d \times d$ Metzler matrices (nonnegative off-diagonal entries) with $\sum_i A_i$ irreducible. The environment $\sigma$ is *Markovian*: a continuous-time chain on the states $1, \dots, N$ with irreducible rates $\xi_{ij}$ and stationary law $\alpha = (\alpha_1, \dots, \alpha_N)$, rescaled so that $\max_j \sum_{i \ne j}\xi_{ij} = 1$. Its jump matrix $Q$ has entries $q_{ij} = \xi_{ij}$ for $i \ne j$ and $q_{ii} = 1 - \sum_{j\ne i} q_{ij}$. The parameter $\omega$ is the switching frequency. The growth rate is the Lyapunov exponent $\Lambda_M(\omega) = \lim_t \frac1t \log\|x(t)\|$. Let $\lambda(A)$ be the spectral abscissa (the largest real part of the eigenvalues of $A$), and let $\bar A = \sum_i \alpha_i A_i$. Let $\bar x, \bar y$ be the right and left Perron eigenvectors of $\bar A$, normalized by $\bar y^{\mathsf T}\bar x = 1$ and $\mathbf 1^{\mathsf T}\bar x = 1$, where $\mathbf 1$ is the vector of ones. Write $I$ for the identity matrix. Write $(Q-I)^{-1}$ for the group inverse of the singular matrix $Q-I$, which is the unique $X$ with $(Q-I)X(Q-I)=Q-I$, $X(Q-I)X=X$ and $X(Q-I)=(Q-I)X$. Write $(Q - I)^{-1}_{ij}$ for its $(i,j)$ entry.

**Theorem.** Assume $\bar A$ is irreducible, as Theorem 1 of the source does. As $\omega \to \infty$, $\Lambda_M(\omega) = \lambda(\bar A) + c_{fM}\,\omega^{-1} + o(\omega^{-1})$ with $c_{fM} = \bar y^{\mathsf T}\big(\sum_{i,j}\alpha_i (Q - I)^{-1}_{ij} A_j(\bar x\bar y^{\mathsf T} - I)A_i\big)\bar x$.

## Expansion

Fast switching averages the matrices instead of their growth rates. In the Markovian case, the leading correction comes from the variance of the environment-specific growth along the averaged eigenvector.

## Sources

- Pierre Monmarché, Sebastian J. Schreiber and Édouard Strickler, "Impacts of Tempo and Mode of Environmental Fluctuations on Population Growth: Slow- and Fast-Limit Approximations of Lyapunov Exponents for Periodic and Random Environments", Bulletin of Mathematical Biology 87 (2025), 81, <https://doi.org/10.1007/s11538-025-01443-z>; numbering as in arXiv:2408.11179: Theorem 1, item 4 (fast Markovian switching), which the source derives from Proposition 2 of Monmarché and Strickler.
