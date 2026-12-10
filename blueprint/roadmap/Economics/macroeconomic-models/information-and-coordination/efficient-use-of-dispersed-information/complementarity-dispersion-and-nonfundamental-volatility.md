# Complementarity, dispersion and non-fundamental volatility

In a [quadratic economy with dispersed information](quadratic-economy-with-dispersed-information.md), let $k$ be the linear equilibrium of
[equilibrium use of dispersed information](equilibrium-use-of-dispersed-information.md), $K(\theta, y)$ its mean action and
$\kappa(\theta) = \kappa_0 + \kappa_1\theta$ the complete-information allocation. With $\alpha < 1$ the degree of coordination and $\delta \in (0, 1)$ the
Bayesian weight on public information,

$$\operatorname{Var}(k - K) = \kappa_1^2\sigma_x^2\Bigl(\frac{(1 - \alpha)(1 - \delta)}{1 - \alpha(1 - \delta)}\Bigr)^2,\qquad \operatorname{Var}(K - \kappa) = \kappa_1^2\sigma_z^2\Bigl(\frac{\delta}{1 - \alpha(1 - \delta)}\Bigr)^2,$$

with variances over $(\theta, y, x)$. As functions of $\alpha$ on $(-\infty, 1)$, the dispersion $\operatorname{Var}(k - K)$ is strictly decreasing and the
non-fundamental volatility $\operatorname{Var}(K - \kappa)$ is strictly increasing.

*Proof.* The linear equilibrium is $k = \kappa_0 + \kappa_1[(1 - \gamma)x + \gamma z]$ with

$$\gamma = \delta + \frac{\alpha\delta(1 - \delta)}{1 - \alpha(1 - \delta)} ,$$

which
simplifies to $\gamma = \delta/(1 - \alpha(1 - \delta))$; hence $1 - \gamma = (1 - \alpha)(1 - \delta)/(1 - \alpha(1 - \delta))$. Integrating $x \sim N(\theta, \sigma_x^2)$ gives
$K = \kappa_0 + \kappa_1[(1 - \gamma)\theta + \gamma z]$, so $k - K = \kappa_1(1 - \gamma)(x - \theta)$ and $K - \kappa = \kappa_1\gamma(z - \theta)$. Here
$\operatorname{Var}(x - \theta) = \sigma_x^2$, and $z - \theta = \lambda\varepsilon + (1 - \lambda)(\mu - \theta)$ has variance

$$\lambda^2\sigma_y^2 + (1 - \lambda)^2\sigma_\theta^2 = \sigma_\theta^2\sigma_y^2/(\sigma_\theta^2 + \sigma_y^2) = \sigma_z^2;$$

this gives the two formulas. For $\alpha < 1$
the denominator $1 - \alpha(1 - \delta)$ is positive, and

$$\frac{d\gamma}{d\alpha} = \frac{\delta(1 - \delta)}{(1 - \alpha(1 - \delta))^2} > 0 .$$

Hence $\gamma > 0$ and $1 - \gamma > 0$, $\gamma^2$ is strictly increasing and $(1 - \gamma)^2$ strictly decreasing in $\alpha$. Finally $\kappa_1 = -U_{k\theta}/(U_{kk} + U_{kK}) \ne 0$
and $\sigma_x, \sigma_z > 0$. $\square$

The source states this as its Corollary 1 and derives the two variance formulas (its (23)) in the Appendix. The proof here is this page's own.

## Depends on

- [Equilibrium use of dispersed information](equilibrium-use-of-dispersed-information.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and A. Pavan, "Efficient use of information and social value of information", *Econometrica* 75(4):1103–1142, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00783.x>, Section 3, Corollary 1 (printed p.1113), and the Appendix, proof of Corollary 1 (printed pp.1131–1132).
