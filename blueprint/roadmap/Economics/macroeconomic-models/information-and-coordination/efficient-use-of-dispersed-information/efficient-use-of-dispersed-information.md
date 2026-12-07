# Efficient allocation under dispersed information

In a [quadratic economy with dispersed information](quadratic-economy-with-dispersed-information.md), let
$\kappa^*(\theta) = \kappa_0^* + \kappa_1^*\theta$ be the first-best allocation and $\alpha^* = 1 - W_{KK}/W_{\sigma\sigma}$.
For every strategy $k$,

$$\mathbb{E}u = \mathbb{E}\,W(\kappa^*(\theta), 0, \theta) + \frac{W_{KK}}{2}\,\mathbb{E}\bigl(K - \kappa^*\bigr)^2 + \frac{W_{\sigma\sigma}}{2}\,\mathbb{E}\bigl(k - K\bigr)^2,$$

so $\kappa^*$ is the first-best allocation. Moreover:

1. A strategy $k$ is efficient if and only if, for almost all $(x, y)$,

    $$k(x, y) = \mathbb{E}\bigl[(1 - \alpha^*)\kappa^*(\theta) + \alpha^* K(\theta, y) \,\big|\, x, y\bigr] .$$

2. The efficient allocation exists, is unique for almost all $(x, y)$, and is the linear strategy

    $$k(x, y) = \kappa^*_0 + \kappa^*_1\bigl[(1 - \gamma^*)x + \gamma^* z\bigr],\qquad \gamma^* = \delta + \frac{\alpha^*\delta(1-\delta)}{1 - \alpha^*(1 - \delta)} .$$

    The relative sensitivity of equilibrium to public noise is inefficiently high exactly when coordination is
inefficiently high: $\gamma \ge \gamma^*$ if and only if $\alpha \ge \alpha^*$.

## Depends on

- [Quadratic economy with dispersed information](quadratic-economy-with-dispersed-information.md)
- [Equilibrium use of dispersed information](equilibrium-use-of-dispersed-information.md)

## Proof depends on

- [Stationary points of convex functions are global minimizers](../../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/is-min-on-of-has-fderiv-at-eq-zero.md)

## Sources

- G.-M. Angeletos and A. Pavan, "Efficient use of information and social value of information", *Econometrica* 75(4):1103–1142, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00783.x>:
    - equation (9) and the paragraph after it (ex ante utility and the first best);
    - Proposition 2, equations (10)–(13), among all strategies;
    - Corollary 3.
