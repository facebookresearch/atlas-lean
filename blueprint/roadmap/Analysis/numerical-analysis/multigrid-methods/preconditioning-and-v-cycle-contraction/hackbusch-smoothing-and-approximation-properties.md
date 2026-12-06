# Hackbusch smoothing and approximation properties for two-grid multigrid

In Hackbusch's multigrid framework, mesh-independent two-grid convergence splits cleanly into a smoothing property quantifying high-frequency damping by the smoother and an approximation property quantifying coarse-grid correction of smooth error.

Let $\{A_\ell\}_{\ell \ge 0}$ be a hierarchy of symmetric positive-definite matrices on nested finite-dimensional spaces $V_\ell$ (with mesh sizes $h_\ell$, Euclidean norms $\|\cdot\|_2$, prolongation $I_{\ell-1}^\ell : V_{\ell-1} \to V_\ell$, restriction $I_\ell^{\ell-1} : V_\ell \to V_{\ell-1}$, and smoother error-propagation matrix $S_\ell$).

1. (**Smoothing property**) The smoother satisfies the smoothing property if there exists a nonincreasing function $\eta : \mathbb{N}_{>0} \to (0, \infty)$ with $\lim_{\nu \to \infty} \eta(\nu) = 0$ independent of $\ell$ such that for all $\ell \ge 1$ and $\nu \ge 1$,

$$
\|A_\ell S_\ell^\nu\|_2 \le \eta(\nu) \|A_\ell\|_2
$$

(for example, damped Jacobi and symmetric Gauss–Seidel satisfy $\eta(\nu) = C / \nu$ or $C / (2\nu + 1)$).

2. (**Approximation property**) The coarse-grid correction satisfies the approximation property if there exists a constant $C_A > 0$ independent of $\ell$ such that for all $\ell \ge 1$,

$$
\bigl\| A_\ell^{-1} - I_{\ell-1}^\ell A_{\ell-1}^{-1} I_\ell^{\ell-1} \bigr\|_2 \le \frac{C_A}{\|A_\ell\|_2}.
$$

## Depends on

- [Two-grid iteration](../two-grid-iteration.md)

## Proof depends on

- [Two-grid iteration](../two-grid-iteration.md)

## Sources

- [W. Hackbusch, *Multi-Grid Methods and Applications*, Springer, 1985](https://doi.org/10.1007/978-3-662-02427-0), Section 6.1, Sections 6.1.2–6.1.3, pp. 113–114.
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 6, Sections 6.4–6.5, pp. 161–165.
