# Weighted off-by-one dynamic IQC for smooth strongly convex gradients

For $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^d)$ ($0 \le \mu < L < \infty$) and any $\bar{\rho} \in [0, 1]$, the gradient operator $\Delta = \nabla f$ satisfies the weighted off-by-one dynamic $\rho$-hard IQC for all $\rho \in [\bar{\rho}, 1]$, coupling consecutive iterates $(y_k, u_k)$ and $(y_{k-1}, u_{k-1})$ through a one-state LTI filter.

Let $0 \le \mu < L < \infty$, let $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^d)$ with minimizer $y_\star$ ($u_\star = 0$), let $\rho \in (0, 1]$, and let $0 \le \bar{\rho} \le \rho$. Define the shifted residual sequences $w_k := u_k - \mu(y_k - y_\star)$ and $v_k := L(y_k - y_\star) - u_k$ (so $w_k + v_k = (L - \mu)(y_k - y_\star)$), with initial state $v_{-1} := 0$. Consider the one-state LTI filter $\Psi_{\text{obo}}$ with output $z_k := (v_k - \bar{\rho}^2 v_{k-1},\; w_k)$ and multiplier $M_{\text{obo}} := \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. Then for every finite horizon $N \ge 0$,

$$
\sum_{k=0}^{N} \rho^{-2k} \bigl\langle w_k,\, v_k - \bar{\rho}^2 v_{k-1} \bigr\rangle \ge 0.
$$

Proof: let $\phi(x) := f(x) - \frac{\mu}{2}\|x\|^2 \in \mathcal{F}_{0, L - \mu}(\mathbb{R}^d)$ and define the shifted convex potential $\tilde{\phi}(x) := \phi(x) - \phi(y_\star) - \langle \nabla \phi(y_\star), x - y_\star \rangle$, which satisfies $\tilde{\phi}(y_\star) = 0$ and $\nabla \tilde{\phi}(y_k) = w_k$. Setting $p_k := (L - \mu)\tilde{\phi}(y_k) - \frac{1}{2}\|w_k\|^2$ (with $p_{-1} := 0$), the $\mathcal{F}_{0, L - \mu}$ interpolation inequality at $(y_\star, y_k)$ yields $p_k \ge 0$, while at $(y_k, y_\star)$ it yields $\langle w_k, v_k \rangle = (L - \mu)\langle w_k, y_k - y_\star \rangle - \|w_k\|^2 \ge p_k$. Similarly, interpolation at $(y_{k-1}, y_k)$ gives $(L - \mu)(\tilde{\phi}(y_k) - \tilde{\phi}(y_{k-1})) \le (L - \mu)\langle w_k, y_k - y_{k-1} \rangle - \frac{1}{2}\|w_k - w_{k-1}\|^2$, which subtracts $\frac{1}{2}(\|w_k\|^2 - \|w_{k-1}\|^2)$ to give $\langle w_k, v_k - v_{k-1} \rangle \ge p_k - p_{k-1}$. Taking the convex combination $(1 - \bar{\rho}^2)\langle w_k, v_k \rangle + \bar{\rho}^2\langle w_k, v_k - v_{k-1} \rangle$ yields $\langle w_k, v_k - \bar{\rho}^2 v_{k-1} \rangle \ge p_k - \bar{\rho}^2 p_{k-1}$, and summing with weights $\rho^{-2k}$ produces

$$
\sum_{k=0}^{N} \rho^{-2k}(p_k - \bar{\rho}^2 p_{k-1}) = \rho^{-2N} p_N + \sum_{k=0}^{N-1} \rho^{-2k}\!\left(1 - \frac{\bar{\rho}^2}{\rho^2}\right) p_k \ge 0
$$

because $p_k \ge 0$ and $\bar{\rho}^2 / \rho^2 \le 1$.

## Depends on

- [Pointwise and dynamic discrete-time integral quadratic constraints](pointwise-and-dynamic-integral-quadratic-constraints.md)
- [Pointwise sector IQC for smooth strongly convex gradients](sector-iqc-for-strongly-convex-smooth-gradients.md)
- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)

## Proof depends on

- [Pointwise sector IQC for smooth strongly convex gradients](sector-iqc-for-strongly-convex-smooth-gradients.md)
- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)

## Sources

- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral quadratic constraints," *SIAM Journal on Optimization* 26(1):57–95, 2016, Lemma 10, [doi:10.1137/15M1009597](https://doi.org/10.1137/15M1009597).
