# Slow periodic switching growth-rate expansion

This page concerns a structured population whose demographic matrix cycles periodically through $N$ environments at frequency $\omega$. It asks how the long-term growth rate behaves to first order in $\omega$ when the switching is very slow ($\omega \to 0$).

**Model.** A structured population $x(t) \in \mathbb{R}^d_+$ (stages, patches or physiological states) follows

$$x'(t) = A_{\sigma(\omega t)}\, x(t),$$

where $A_1, \dots, A_N$ are $d \times d$ Metzler matrices (nonnegative off-diagonal entries) with $\sum_i A_i$ irreducible. The environment $\sigma$ is *periodic*: it has period $1$, spends the fraction $\alpha_i$ of each period in state $i$, and visits $1, \dots, N$ in order. The parameter $\omega$ is the switching frequency. The growth rate is the Lyapunov exponent $\Lambda_p(\omega) = \lim_t \frac1t \log\|x(t)\|$. Let $\lambda(A)$ be the spectral abscissa (the largest real part of the eigenvalues of $A$), and let $\bar A = \sum_i \alpha_i A_i$. Let $x_i, y_i$ be the right and left Perron eigenvectors of $A_i$, normalized by $y_i^{\mathsf T}x_i = 1$ and $\mathbf 1^{\mathsf T}x_i = 1$, where $\mathbf 1$ is the vector of ones. Indices are taken mod $N$, so $y_{N+1} = y_1$.

**Theorem.** Assume $\bar A$ is irreducible, as Theorem 1 of the source does. If all $A_i$ are irreducible, $\Lambda_p(\omega) = \sum_i \alpha_i \lambda(A_i) + c_{sp}\,\omega + o(\omega)$ as $\omega \to 0$, with $c_{sp} = \sum_{i=1}^N \ln(x_i^{\mathsf T} y_{i+1})$ (indices mod $N$).

## Expansion

Slow switching lets the population settle into each environment's stable stage distribution $x_i$, so growth averages the $\lambda(A_i)$. At each switch the population must project from $x_i$ onto the new reproductive values $y_{i+1}$, which costs $\ln(x_i^{\mathsf T}y_{i+1})$ at that switch (a single term can be positive).

## Sources

- Pierre Monmarché, Sebastian J. Schreiber and Édouard Strickler, "Impacts of Tempo and Mode of Environmental Fluctuations on Population Growth: Slow- and Fast-Limit Approximations of Lyapunov Exponents for Periodic and Random Environments", Bulletin of Mathematical Biology 87 (2025), 81, <https://doi.org/10.1007/s11538-025-01443-z>; numbering as in arXiv:2408.11179: Theorem 1, item 1 (slow periodic switching).
