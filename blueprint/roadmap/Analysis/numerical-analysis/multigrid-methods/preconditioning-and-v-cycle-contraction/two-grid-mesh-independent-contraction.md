# Mesh-independent two-grid multigrid contraction theorem

Whenever the smoothing and approximation properties hold with level-independent constants, the two-grid multigrid error-propagation operator contracts uniformly in mesh size once a fixed number of smoothing steps is performed.

Let $M_\ell(\nu) = (I - I_{\ell-1}^\ell A_{\ell-1}^{-1} I_\ell^{\ell-1} A_\ell) S_\ell^\nu$ be the two-grid iteration matrix with $\nu \ge 1$ pre-smoothing steps, and suppose the Hackbusch smoothing property $\|A_\ell S_\ell^\nu\|_2 \le \eta(\nu) \|A_\ell\|_2$ (with $\eta(\nu) \to 0$ as $\nu \to \infty$) and approximation property $\|A_\ell^{-1} - I_{\ell-1}^\ell A_{\ell-1}^{-1} I_\ell^{\ell-1}\|_2 \le C_A / \|A_\ell\|_2$ hold uniformly for all levels $\ell \ge 1$. Then for every $\ell \ge 1$ and $\nu \ge 1$,

$$
\|M_\ell(\nu)\|_2 \le C_A \, \eta(\nu).
$$

In particular, for every target contraction rate $\rho \in (0, 1)$, there exists a threshold $\nu_0 = \nu_0(\rho) \ge 1$ independent of the level $\ell$ (and mesh size $h_\ell$) such that $\|M_\ell(\nu)\|_2 \le \rho < 1$ for every $\nu \ge \nu_0$. The proof factors $M_\ell(\nu) = (A_\ell^{-1} - I_{\ell-1}^\ell A_{\ell-1}^{-1} I_\ell^{\ell-1}) (A_\ell S_\ell^\nu)$ and applies submultiplicativity of the operator norm, cancelling $\|A_\ell\|_2$.

## Depends on

- [Hackbusch smoothing and approximation properties for two-grid multigrid](hackbusch-smoothing-and-approximation-properties.md)
- [Two-grid iteration](../two-grid-iteration.md)

## Proof depends on

- [Hackbusch smoothing and approximation properties for two-grid multigrid](hackbusch-smoothing-and-approximation-properties.md)
- [Two-grid iteration](../two-grid-iteration.md)

## Sources

- [W. Hackbusch, *Multi-Grid Methods and Applications*, Springer, 1985](https://doi.org/10.1007/978-3-662-02427-0), Section 6.1.4, Theorem 6.1.7, p. 114.
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 6, Theorem 6.5.2, pp. 164–165.
