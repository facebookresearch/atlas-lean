# Two-timescale gradient descent-ascent for nonconvex-concave minimax problems

Two-timescale gradient descent-ascent finds epsilon-stationary points of nonconvex-strongly-concave minimax problems in O(kappa^2 epsilon^{-2}) iterations, and nearly epsilon-stationary points of nonconvex-concave ones, Lipschitz in x, in O(epsilon^{-6}) iterations.

**Theorem (two-timescale gradient descent-ascent).** Let $f : \mathbb{R}^m \times \mathbb{R}^n \to \mathbb{R}$ be $\ell$-smooth with $\ell > 0$, let $\mathcal{Y} \subseteq \mathbb{R}^n$ be nonempty, convex and compact with diameter $D$ (so that the maximum defining $\Phi$ is attained and the projection $\Pi_{\mathcal{Y}}$ is defined), and let $\Phi(x) = \max_{y \in \mathcal{Y}} f(x, y)$ be bounded below. Two-timescale GDA starts from $x_0$ and $y_0 \in \mathcal{Y}$ and iterates $x_{t} = x_{t-1} - \eta_x \nabla_x f(x_{t-1}, y_{t-1})$ and $y_{t} = \Pi_{\mathcal{Y}}\bigl( y_{t-1} + \eta_y \nabla_y f(x_{t-1}, y_{t-1}) \bigr)$. Stochastic GDA replaces the gradients by averages over $M$ fresh i.i.d. samples, independent of the past, of an oracle $G(x, y, \xi)$ with $\mathbb{E}\,G(x, y, \xi) = \nabla f(x, y)$ and $\mathbb{E}\|G(x, y, \xi) - \nabla f(x, y)\|^2 \le \sigma^2$.

1. If $f(x, \cdot)$ is $\mu$-strongly concave for every $x$, with $\kappa = \ell / \mu$, then $\Phi$ is $(\ell + \kappa \ell)$-smooth, and with $\eta_x = \Theta(1/(\kappa^2 \ell))$ and $\eta_y = \Theta(1/\ell)$ GDA returns an $\varepsilon$-stationary point of $\Phi$, $\|\nabla \Phi(x)\| \le \varepsilon$, within

$$
O\Bigl( \frac{\kappa^2 \ell \, \Delta_\Phi + \kappa \ell^2 D^2}{\varepsilon^2} \Bigr)
$$

iterations, where $\Delta_\Phi = \Phi(x_0) - \inf \Phi$; stochastic GDA with the same steps and batch size $M = \Theta(\max\{1, \kappa\sigma^2 \varepsilon^{-2}\})$ has the same iteration bound for stationarity in expectation, $\mathbb{E}\|\nabla \Phi(\hat x)\| \le \varepsilon$ at a uniformly random iterate $\hat x$ (for $\sigma = 0$ it is GDA itself).
2. If $f(x, \cdot)$ is concave for every $x$ and, in addition, $f(\cdot, y)$ is $L$-Lipschitz for every $y \in \mathcal{Y}$, with $L > 0$ and $D > 0$ (if $D = 0$, then $\mathcal{Y}$ is a point and the problem is the minimization of a smooth function, covered by gradient descent), then $\Phi$ is $\ell$-weakly convex and $L$-Lipschitz, and with $\eta_x = \Theta(\varepsilon^4 / (\ell^3 L^2 D^2))$ and $\eta_y = \Theta(1/\ell)$ GDA returns a point whose Moreau envelope $\Phi_{1/(2\ell)}$ has gradient norm at most $\varepsilon$ within

$$
O\Bigl( \frac{\ell^3 L^2 D^2 \hat\Delta_\Phi}{\varepsilon^6} + \frac{\ell^3 D^2 \hat\Delta_0}{\varepsilon^4} \Bigr)
$$

iterations, with $\hat\Delta_\Phi = \Phi_{1/(2\ell)}(x_0) - \inf \Phi_{1/(2\ell)}$ and $\hat\Delta_0 = \Phi(x_0) - f(x_0, y_0)$; for $\sigma > 0$, stochastic GDA with $\eta_x = \Theta(\varepsilon^4 / (\ell^3 D^2 (L^2 + \sigma^2)))$, $\eta_y = \Theta(\varepsilon^2/(\ell\sigma^2))$ and $M = 1$ needs, for stationarity in expectation, a number of stochastic gradients of order $\varepsilon^{-8}$, with constants depending on $\ell, L, D, \sigma$ and the initial gaps.

The Lipschitz hypothesis in item 2 is needed for the Lipschitz bound on $\Phi$ that the analysis uses (its weak convexity follows from the smoothness of $f$ alone); it is not implied by smoothness on an unbounded domain.

## Expansion

In the strongly concave case, Danskin's theorem gives $\nabla \Phi(x) = \nabla_x f(x, y^*(x))$ with $y^*$ $\kappa$-Lipschitz; the proof tracks the coupled potential $\Phi(x_t)$ plus a multiple of $\|y_t - y^*(x_t)\|^2$, using the faster ascent timescale to keep $y_t$ close to $y^*(x_t)$. In the concave case it uses the Moreau envelope of the weakly convex $\Phi$ as the potential and bounds the gap $\Phi(x_t) - f(x_t, y_t)$, which requires the uniform Lipschitz bound in $x$ and the diameter of $\mathcal{Y}$. Pages needed: Danskin's theorem and smoothness of $\Phi$, the Lipschitz continuity of $y^*$, the coupled potential recursion, weak convexity of $\Phi$ in the concave case, and the Moreau-envelope stationarity measure.

## Depends on

- [Extragradient and optimistic gradient descent-ascent](../../../../../GameTheory/noncooperative-games/adaptive-heuristics/last-iterate-convergence-in-monotone-games/extragradient-and-optimistic-gradient.md)

## Proof depends on

- [Extragradient and optimistic gradient descent-ascent](../../../../../GameTheory/noncooperative-games/adaptive-heuristics/last-iterate-convergence-in-monotone-games/extragradient-and-optimistic-gradient.md)

## Sources

- T. Lin, C. Jin and M. I. Jordan, *On gradient descent ascent for nonconvex-concave minimax problems*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119, 6083-6093, 2020; numbering of arXiv:1906.00331v10, Assumptions 4.1, 4.2 and 4.7 and Theorems 4.4, 4.5, 4.9 and 4.10. <https://arxiv.org/abs/1906.00331v10>
