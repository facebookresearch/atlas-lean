# Arbitrarily slow convergence for 1D second integration without a source condition

Dropping the source condition $x^\dagger = (T^* T)^{1/2} w$ on the 1D second-integration operator $T$ ($\sigma_k = k^{-2}$) destroys every uniform algebraic convergence rate in $\delta$: by Schock's Banach–Steinhaus theorem convergence can be arbitrarily slow, witnessed explicitly in $L^2(0, \pi)$.

**Theorem (Hypothesis-removal check).** Let $T : L^2(0, \pi) \to L^2(0, \pi)$ be the [1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md) with singular system $(k^{-2}, e_k, e_k)_{k \ge 1}$.

1. **No uniform algebraic rate:** For any convergent linear regularization method $(R_\alpha, \alpha(\delta))$ and any positive decay function $\psi(\delta) \to 0^+$ (in particular, $\psi(\delta) = \delta^\gamma$ for every $\gamma > 0$), there exists $x^\dagger \in L^2(0, \pi)$ such that

$$
\limsup_{\delta \to 0^+} \frac{1}{\psi(\delta)} \sup_{\|y^\delta - T x^\dagger\|_{L^2} \le \delta} \|R_{\alpha(\delta)} y^\delta - x^\dagger\|_{L^2} = \infty.
$$

2. **Explicit sub-algebraic witness for Tikhonov regularization:** The vector

$$
x^\dagger := \sum_{k=1}^\infty \frac{1}{\sqrt{k}\, \log(k + 2)}\, e_k
$$

belongs to $L^2(0, \pi)$ (outside every Hölder source space $\operatorname{range}((T^* T)^\nu)$ with $\nu > 0$), and for every $0 < \alpha \le 1$ its noise-free Tikhonov bias satisfies

$$
\|x_\alpha - x^\dagger\|_{L^2} = \|\alpha(T^* T + \alpha I)^{-1} x^\dagger\|_{L^2} \ge \frac{1}{2 \sqrt{\log(\alpha^{-1/4} + 3)}},
$$

which decays slower than $\alpha^\gamma$ (and hence slower than $\delta^\gamma$ under any polynomial choice $\alpha(\delta) \asymp \delta^p$) for every $\gamma > 0$.

**Proof.** Part (1) follows immediately from [Schock's theorem](schock-arbitrarily-slow-convergence.md) because $T$ is compact of infinite rank and therefore has non-closed range. For (2), $\sum_{k=1}^\infty k^{-1} (\log(k+2))^{-2} < \infty$ by the integral test, so $x^\dagger \in L^2(0, \pi)$. Given $0 < \alpha \le 1$, set $N := \lceil \alpha^{-1/4} \rceil \ge 1$. For every $k \ge N$, $k^{-4} \le N^{-4} \le \alpha$, so $\frac{\alpha}{k^{-4} + \alpha} \ge \frac{1}{2}$. Hence

$$
\|x_\alpha - x^\dagger\|_{L^2}^2 \ge \frac{1}{4} \sum_{k=N}^\infty \frac{1}{k (\log(k+2))^2} \ge \frac{1}{4} \int_N^\infty \frac{dt}{(t+2)(\log(t+2))^2} = \frac{1}{4 \log(N+2)} \ge \frac{1}{4 \log(\alpha^{-1/4} + 3)},
$$

using $N \le \alpha^{-1/4} + 1$. Taking square roots completes the proof.

## Depends on

- [Singular system of the 1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md)
- [Schock's theorem on arbitrarily slow convergence](schock-arbitrarily-slow-convergence.md)

## Proof depends on

- [Singular system of the 1D Dirichlet second-integration operator](second-integration-compact-operator-svd.md)
- [Schock's theorem on arbitrarily slow convergence](schock-arbitrarily-slow-convergence.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../bounded-operators/uniform-boundedness-principle/uniform-boundedness-principle.md)

## Sources

- E. Schock, [*Approximate solution of ill-posed equations: arbitrarily slow convergence vs. superconvergence*](https://doi.org/10.1007/978-3-0348-9317-6_20), ISNM 73, Birkhäuser, 1985, 234–243.
- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 3.2.
