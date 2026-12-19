# Global stability of Kelly's primal congestion control algorithm

Kelly's primal rate-control differential equations, where each source adjusts its rate smoothly by additive increase and congestion-proportional multiplicative decrease against continuous link price functions, converge globally to the unique maximizer of a strictly concave network Lyapunov function.

In the [Kelly NUM model](network-utility-maximization-primal-and-dual.md) with weights $w_r > 0$, gain $\kappa > 0$, and for each link $j \in J$ a nonnegative, continuous, increasing price function $p_j : [0, \infty) \to [0, \infty)$ that is not identically zero, consider the *primal congestion-control ODEs*

$$
\frac{d}{dt} x_r(t) = \kappa \left( w_r - x_r(t) \sum_{j \in r} \mu_j(t) \right), \qquad \mu_j(t) = p_j\!\left(\sum_{s : j \in s} x_s(t)\right)
$$

for $r \in R$ and initial rates $x(0) \in (0, \infty)^{|R|}$. Define the relaxed network objective

$$
\mathcal{U}(x) = \sum_{r \in R} w_r \log x_r - \sum_{j \in J} \int_0^{\sum_{s : j \in s} x_s} p_j(y)\,dy.
$$

**Theorem (Kelly–Maulloo–Tan, Theorem 1).** The function $\mathcal{U}(x)$ is strictly concave on $(0, \infty)^{|R|}$ with a unique interior maximizer $\bar{x}$, and $-\mathcal{U}(x)$ is a strict Lyapunov function for the primal ODE system: along every trajectory $x(t)$, $\frac{d}{dt}\mathcal{U}(x(t)) > 0$ whenever $x(t) \ne \bar{x}$, so $\bar{x}$ is globally asymptotically stable and every positive trajectory converges to $\bar{x}$.

## Proof sketch

Strict concavity of $\mathcal{U}$ follows from strict concavity of $w_r \log x_r$ ($w_r > 0$) and convexity of $\int_0^y p_j(u)\,du$ ($p_j$ increasing); because each $p_j$ is nonnegative, increasing, and not identically zero, $\mathcal{U}(x) \to -\infty$ whenever any $x_r \to 0^+$ or $\|x\| \to \infty$, guaranteeing a unique interior maximizer $\bar{x}$. Direct differentiation gives

$$
\frac{\partial \mathcal{U}}{\partial x_r} = \frac{w_r}{x_r} - \sum_{j \in r} \mu_j
$$

with $\mu_j = p_j(y_j)$ and $y_j = \sum_{s : j \in s} x_s$, so along any positive trajectory $x(t)$,

$$
\frac{d}{dt} \mathcal{U}(x(t)) = \sum_{r \in R} \frac{\partial \mathcal{U}}{\partial x_r} \frac{dx_r}{dt} = \kappa \sum_{r \in R} \frac{1}{x_r(t)} \left( w_r - x_r(t) \sum_{j \in r} \mu_j(t) \right)^2 \ge 0,
$$

with equality if and only if $\nabla \mathcal{U}(x(t)) = 0$, i.e., $x(t) = \bar{x}$. By [Lyapunov's direct method](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md), $\bar{x}$ is globally asymptotically stable.

## Depends on

- [Kelly network utility maximization primal and dual decomposition](network-utility-maximization-primal-and-dual.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Proof depends on

- [Kelly network utility maximization primal and dual decomposition](network-utility-maximization-primal-and-dual.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Sources

- F. P. Kelly, A. K. Maulloo and D. K. H. Tan, "Rate Control for Communication Networks: Shadow Prices, Proportional Fairness and Stability", *Journal of the Operational Research Society* 49(3):237–252, 1998, [doi:10.1057/palgrave.jors.2600523](https://doi.org/10.1057/palgrave.jors.2600523), Section "A primal algorithm", Equations (5)–(7) and Theorem 1.
