# Fast periodic switching growth-rate expansion

This page concerns a structured population whose demographic matrix cycles periodically through $N$ environments at frequency $\omega$. It asks how the long-term growth rate behaves to first order in $\omega^{-1}$ when the switching is very fast ($\omega \to \infty$).

**Model.** A structured population $x(t) \in \mathbb{R}^d_+$ (stages, patches or physiological states) follows

$$x'(t) = A_{\sigma(\omega t)}\, x(t),$$

where $A_1, \dots, A_N$ are $d \times d$ Metzler matrices (nonnegative off-diagonal entries) with $\sum_i A_i$ irreducible. The environment $\sigma$ is *periodic*: it has period $1$, spends the fraction $\alpha_i$ of each period in state $i$, and visits $1, \dots, N$ in order. The parameter $\omega$ is the switching frequency. The growth rate is the Lyapunov exponent $\Lambda_p(\omega) = \lim_t \frac1t \log\|x(t)\|$. Let $\lambda(A)$ be the spectral abscissa (the largest real part of the eigenvalues of $A$), and let $\bar A = \sum_i \alpha_i A_i$. Let $\bar x, \bar y$ be the right and left Perron eigenvectors of $\bar A$, normalized by $\bar y^{\mathsf T}\bar x = 1$ and $\mathbf 1^{\mathsf T}\bar x = 1$, where $\mathbf 1$ is the vector of ones. Write $[A, B] = AB - BA$ for the commutator of two matrices.

**Theorem.** Assume $\bar A$ is irreducible, as Theorem 1 of the source does. Then $\Lambda_p(\omega) = \lambda(\bar A) + c_{fp}\,\omega^{-1} + o(\omega^{-1})$ as $\omega \to \infty$, with $c_{fp} = \bar y^{\mathsf T}\big(\tfrac12\sum_{i<j}\alpha_i\alpha_j[A_j, A_i]\big)\bar x$.

## Expansion

Fast switching averages the matrices instead of their growth rates. In the periodic case, the leading correction comes from commutators.

## Sources

- Pierre Monmarché, Sebastian J. Schreiber and Édouard Strickler, "Impacts of Tempo and Mode of Environmental Fluctuations on Population Growth: Slow- and Fast-Limit Approximations of Lyapunov Exponents for Periodic and Random Environments", Bulletin of Mathematical Biology 87 (2025), 81, <https://doi.org/10.1007/s11538-025-01443-z>; numbering as in arXiv:2408.11179: Theorem 1, item 2 (fast periodic switching).
