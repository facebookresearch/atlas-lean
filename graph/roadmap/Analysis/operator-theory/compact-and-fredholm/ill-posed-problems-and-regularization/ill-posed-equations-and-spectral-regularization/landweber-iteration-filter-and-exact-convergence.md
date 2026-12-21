# Landweber iteration as a spectral filter and exact-data convergence

For a bounded linear operator $T : H_1 \to H_2$ with step size $0 < \omega \le 1 / \|T\|^2$, the $k$-th Landweber iterate is a spectral filter with infinite qualification and stability bound $\sqrt{\omega k}$ that converges in norm to $T^\dagger y$ for every $y \in \mathcal{D}(T^\dagger)$.

**Theorem (Landweber, 1951).** Let $T : H_1 \to H_2$ be a nonzero bounded linear operator between complex Hilbert spaces, and choose a relaxation parameter $\omega \in (0, 2 / \|T\|^2)$. Starting from $x_0 = 0$, define the **Landweber iterates** for data $y \in H_2$ by

$$
x_{k+1} := x_k + \omega T^*(y - T x_k) \qquad (k = 0, 1, 2, \dots).
$$

1. **Closed spectral filter form:** For every $k \ge 1$, $x_k = g_k(T^* T) T^* y$ where

$$
g_k(\lambda) = \omega \sum_{j=0}^{k-1} (1 - \omega \lambda)^j = \frac{1 - (1 - \omega \lambda)^k}{\lambda}, \qquad r_k(\lambda) = (1 - \omega \lambda)^k \qquad (\lambda \in (0, \|T\|^2]).
$$

2. **Infinite qualification for $0 < \omega \le 1 / \|T\|^2$:** Setting $\alpha = 1/k$ and assuming $0 < \omega \le 1 / \|T\|^2$, the family $(g_k)_{k \ge 1}$ is a spectral filter family with stability bound $\sup_{\lambda \in (0, \|T\|^2]} \sqrt{\lambda}\,|g_k(\lambda)| \le \sqrt{\omega k}$ and infinite qualification $\nu_0 = \infty$: for every $\nu > 0$,

$$
\sup_{\lambda \in (0, \|T\|^2]} \lambda^\nu (1 - \omega \lambda)^k \le \left(\frac{\nu}{e \omega}\right)^\nu k^{-\nu} \qquad (k \ge 1).
$$

3. **Exact-data convergence:** For every $\omega \in (0, 2 / \|T\|^2)$ and every $y \in \mathcal{D}(T^\dagger)$, $\lim_{k \to \infty} \|x_k - T^\dagger y\| = 0$.

**Proof sketch.** Induction gives $x_k = \omega \sum_{j=0}^{k-1}(I - \omega T^* T)^j T^* y$, yielding (1). Since $0 < \omega \lambda < 2$ on $(0, \|T\|^2]$, we have $|1 - \omega \lambda| < 1$, so $r_k(\lambda) \to 0$ pointwise while $|\lambda g_k(\lambda)| \le 2$, and dominated convergence in the spectral representation of $T^* T$ implies $x_k \to T^\dagger y$ for all $y \in \mathcal{D}(T^\dagger)$. When $0 < \omega \le 1/\|T\|^2$, $1 - \omega \lambda \in [0, 1)$ and $1 - (1 - \omega \lambda)^k \le \min(1, k \omega \lambda) \le \sqrt{k \omega \lambda}$ gives $\sqrt{\lambda} g_k(\lambda) \le \sqrt{\omega k}$, while $\lambda^\nu (1 - \omega \lambda)^k \le \lambda^\nu e^{-k \omega \lambda} \le (\nu / (e \omega))^\nu k^{-\nu}$.

## Depends on

- [Spectral filter regularization and qualification](spectral-filter-regularization.md)
- [Moore–Penrose generalized inverse of a bounded linear operator](moore-penrose-generalized-inverse.md)

## Proof depends on

- [Spectral filter regularization and qualification](spectral-filter-regularization.md)
- [Pointwise convergence criterion for linear regularization methods](pointwise-convergence-regularization-criterion.md)

## Sources

- L. Landweber, [*An iteration formula for Fredholm integral equations of the first kind*](https://doi.org/10.2307/2372313), Amer. J. Math. 73(3) (1951), 615–624.
- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 6.1.
