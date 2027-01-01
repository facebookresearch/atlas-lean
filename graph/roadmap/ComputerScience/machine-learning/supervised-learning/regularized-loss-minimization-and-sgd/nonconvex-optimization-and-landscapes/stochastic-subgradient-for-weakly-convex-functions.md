# Stochastic subgradient method for weakly convex functions

The projected stochastic subgradient method on a weakly convex function produces, after T steps, a point whose Moreau envelope has expected squared gradient norm of order T^{-1/2}, so it is near a nearly stationary point.

**Theorem (stochastic subgradient method for weakly convex functions).** Let $\mathcal{X} \subseteq \mathbb{R}^d$ be closed and convex and $f : \mathbb{R}^d \to \mathbb{R}$ be $\rho$-weakly convex with $\rho > 0$, meaning $f + \frac{\rho}{2}\|\cdot\|^2$ is convex, and let $\varphi = f + \iota_{\mathcal{X}}$ with $\inf \varphi > -\infty$. Suppose i.i.d. samples $\xi_t$ and a measurable map $G$ give $\mathbb{E}_\xi G(x, \xi) \in \partial f(x)$ and $\mathbb{E}_\xi \|G(x, \xi)\|^2 \le L^2$ for $x$ in an open set containing $\mathcal{X}$. From a fixed $x_0 \in \mathcal{X}$ and with steps $\alpha_t > 0$ run $x_{t+1} = \Pi_{\mathcal{X}}\bigl( x_t - \alpha_t G(x_t, \xi_t) \bigr)$ for $t = 0, \dots, T$ and output $x_{t^*}$ with $t^*$ drawn independently of the iterates, with probability proportional to $\alpha_t$. For $\bar\rho > \rho$ let $\varphi_{1/\bar\rho}(x) = \min_y \{ \varphi(y) + \frac{\bar\rho}{2} \|y - x\|^2 \}$ be the Moreau envelope. Then

$$
\mathbb{E}\, \bigl\| \nabla \varphi_{1/\bar\rho}(x_{t^*}) \bigr\|^2 \le \frac{\bar\rho}{\bar\rho - \rho} \cdot \frac{\bigl( \varphi_{1/\bar\rho}(x_0) - \inf \varphi \bigr) + \frac{\bar\rho L^2}{2} \sum_{t=0}^{T} \alpha_t^2}{\sum_{t=0}^{T} \alpha_t} .
$$

In particular, with $\bar\rho = 2\rho$ and the constant step $\alpha_t = \gamma / \sqrt{T + 1}$ for some $\gamma > 0$,

$$
\mathbb{E}\, \bigl\| \nabla \varphi_{1/(2\rho)}(x_{t^*}) \bigr\|^2 \le 2 \cdot \frac{\varphi_{1/(2\rho)}(x_0) - \inf \varphi + \rho L^2 \gamma^2}{\gamma \sqrt{T + 1}} ,
$$

and, for $L > 0$, choosing $\gamma = \sqrt{\Delta / (\rho L^2)}$ with $\Delta = \varphi_{1/(2\rho)}(x_0) - \inf \varphi > 0$ gives the bound $4 \sqrt{\rho L^2 \Delta / (T + 1)}$. A small $\|\nabla \varphi_{1/\bar\rho}(x)\|$ means $x$ is within $\|\nabla \varphi_{1/\bar\rho}(x)\|/\bar\rho$ of a point $\hat x$ with $\operatorname{dist}(0, \partial \varphi(\hat x)) \le \|\nabla \varphi_{1/\bar\rho}(x)\|$.

## Expansion

The Moreau envelope serves as a potential: evaluating it at the next iterate with the proximal point of the current iterate as a test point, and using weak convexity, gives, in conditional expectation, a one-step decrease by $\alpha_t (\bar\rho - \rho)\bar\rho^{-1} \|\nabla \varphi_{1/\bar\rho}(x_t)\|^2$ up to a variance term $\alpha_t^2 \bar\rho L^2 / 2$. Summing and normalizing gives the bound. For convex $f$ ($\rho = 0$) the specialization $\bar\rho = 2\rho$ is not available and one uses the general inequality with any $\bar\rho > 0$. Pages needed: weak convexity and its Moreau envelope (smoothness and gradient formula), the near-stationarity interpretation, the one-step envelope decrease, and the step-size tuning.

## Depends on

- [Nonconvex SGD stationarity rate for smooth objectives](nonconvex-sgd-stationarity-rate.md)

## Proof depends on

- [Nonconvex SGD stationarity rate for smooth objectives](nonconvex-sgd-stationarity-rate.md)

## Sources

- D. Davis and D. Drusvyatskiy, *Stochastic model-based minimization of weakly convex functions*, SIAM Journal on Optimization 29(1), 207-239, 2019, Theorem 3.1, with numbering as in arXiv:1803.06523v3. <https://doi.org/10.1137/18M1178244>
