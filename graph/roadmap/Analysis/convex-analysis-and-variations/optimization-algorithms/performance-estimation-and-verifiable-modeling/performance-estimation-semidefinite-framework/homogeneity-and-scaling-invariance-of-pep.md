# Homogeneity and scaling invariance of PEP

Rescaling the domain by $\alpha > 0$ and the function values by $\beta > 0$ maps $\mathcal{F}_{\mu, L}(H)$ bijectively onto $\mathcal{F}_{(\beta/\alpha^2)\mu, (\beta/\alpha^2)L}(H)$, reducing any PEP with parameters $(L, \mu, R)$ and dimensionless step array $L \mathbf{h}$ to the normalized case $L = 1$ and $R = 1$.

Let $H$ be a real Hilbert space, let $0 \le \mu < L < \infty$, let $R > 0$ (initial distance bound $\|x_0 - x_\star\|^2 \le R^2$, i.e., $D = R^2$), and let $\alpha, \beta > 0$. For any function $f \in \mathcal{F}_{\mu, L}(H)$, define the rescaled function $\hat{f}(y) := \beta f(\alpha^{-1} y)$ ($y \in H$).

1. $\nabla \hat{f}(y) = (\beta/\alpha) \nabla f(\alpha^{-1} y)$ and $\hat{f} \in \mathcal{F}_{\hat{\mu}, \hat{L}}(H)$ where $\hat{\mu} = (\beta/\alpha^2)\mu$ and $\hat{L} = (\beta/\alpha^2) L$ (preserving the condition ratio $\kappa = L/\mu$ when $\mu > 0$).
2. Under an $N$-step FSLFOM with dimensionless step array $\tilde{h}_{k, j} = L h_{k, j}$ (so $\hat{h}_{k, j} = \tilde{h}_{k, j} / \hat{L} = (\alpha^2/\beta) h_{k, j}$), the trajectory starting at $y_0 = \alpha x_0$ satisfies $y_k = \alpha x_k$ and $\hat{f}(y_k) - \hat{f}(y_\star) = \beta(f(x_k) - f(x_\star))$ for every $k = 0, \dots, N$.

Choosing $\alpha = 1/R$ and $\beta = 1/(L R^2)$ yields the exact scaling laws for worst-case objective suboptimality ($w_{\text{obj}}$) and squared-distance ($w_{\text{dist}}$) criteria under $\|x_0 - x_\star\|^2 \le D = R^2$:

$$
w_{\text{obj}}(\mathbf{h}, \mathcal{F}_{\mu, L}, N, R^2) = L R^2 \, w_{\text{obj}}(L \mathbf{h}, \mathcal{F}_{\mu/L, 1}, N, 1), \qquad w_{\text{dist}}(\mathbf{h}, \mathcal{F}_{\mu, L}, N, R^2) = R^2 \, w_{\text{dist}}(L \mathbf{h}, \mathcal{F}_{\mu/L, 1}, N, 1).
$$

## Depends on

- [The Performance Estimation Problem](performance-estimation-problem.md)
- [The class of smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-function-class.md)

## Proof depends on

- [The Performance Estimation Problem](performance-estimation-problem.md)
- [The class of smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-function-class.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 3.5, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Section 2.1, [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
