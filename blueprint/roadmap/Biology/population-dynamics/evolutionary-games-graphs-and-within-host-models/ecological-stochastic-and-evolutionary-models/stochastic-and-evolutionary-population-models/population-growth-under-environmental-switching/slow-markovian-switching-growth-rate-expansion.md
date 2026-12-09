# Slow Markovian switching growth-rate expansion

This page concerns a structured population whose demographic matrix switches among $N$ environments as a continuous-time Markov chain run at frequency $\omega$. It asks how the long-term growth rate behaves to first order in $\omega$ when the switching is very slow ($\omega \to 0$).

**Model.** A structured population $x(t) \in \mathbb{R}^d_+$ (stages, patches or physiological states) follows

$$x'(t) = A_{\sigma(\omega t)}\, x(t),$$

where $A_1, \dots, A_N$ are $d \times d$ Metzler matrices (nonnegative off-diagonal entries) with $\sum_i A_i$ irreducible. The environment $\sigma$ is *Markovian*: a continuous-time chain on the states $1, \dots, N$ with irreducible rates $\xi_{ij}$ and stationary law $\alpha = (\alpha_1, \dots, \alpha_N)$, rescaled so that $\max_j \sum_{i \ne j}\xi_{ij} = 1$. Its jump matrix $Q$ has entries $q_{ij} = \xi_{ij}$ for $i \ne j$ and $q_{ii} = 1 - \sum_{j\ne i} q_{ij}$. The parameter $\omega$ is the switching frequency. The growth rate is the Lyapunov exponent $\Lambda_M(\omega) = \lim_t \frac1t \log\|x(t)\|$. Let $\lambda(A)$ be the spectral abscissa (the largest real part of the eigenvalues of $A$), and let $\bar A = \sum_i \alpha_i A_i$. Let $x_i, y_i$ be the right and left Perron eigenvectors of $A_i$, normalized by $y_i^{\mathsf T}x_i = 1$ and $\mathbf 1^{\mathsf T}x_i = 1$, where $\mathbf 1$ is the vector of ones.

**Theorem.** Assume $\bar A$ is irreducible, as Theorem 1 of the source does. As $\omega \to 0$, if all $A_i$ are irreducible, $\Lambda_M(\omega) = \sum_i \alpha_i \lambda(A_i) + c_{sM}\,\omega + o(\omega)$ with $c_{sM} = \sum_{i,j}\alpha_i q_{ij}\ln(y_j^{\mathsf T}x_i)$.

## Expansion

Slow switching lets the population settle into each environment's stable stage distribution $x_i$, so growth averages the $\lambda(A_i)$. At each switch the population must project from $x_i$ onto the new reproductive values $y_j$, which costs $\ln(y_j^{\mathsf T}x_i)$ at that switch (a single term can be positive).

## Sources

- Pierre Monmarché, Sebastian J. Schreiber and Édouard Strickler, "Impacts of Tempo and Mode of Environmental Fluctuations on Population Growth: Slow- and Fast-Limit Approximations of Lyapunov Exponents for Periodic and Random Environments", Bulletin of Mathematical Biology 87 (2025), 81, <https://doi.org/10.1007/s11538-025-01443-z>; numbering as in arXiv:2408.11179: Theorem 1, item 3 (slow Markovian switching).
