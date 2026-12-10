# Price-dividend ratio in the Burnside asset-pricing model

A representative agent maximizes $\mathbb{E}_0\sum_t\beta^tC_t^\theta/\theta$, with $0 < \beta < 1$, $\theta < 1$ and $\theta \ne 0$, subject to
$p_te_{t+1} + C_t = p_te_t + d_te_t$ and a no-Ponzi borrowing limit. Here $p_t$ is the price of a tree, $e_t$ the trees held, and $d_t$ the dividend per
tree. Dividends grow as $d_{t+1} = e^{x_{t+1}}d_t$, where

$$x_{t+1} = (1 - \rho)\bar x + \rho x_t + \eta\sigma\epsilon_{t+1},\qquad |\rho| < 1,\ \eta > 0,\ \sigma \ge 0,$$

and the $\epsilon_t$ are i.i.d. standard normal. In equilibrium $C_t = d_t$ and $e_t = 1$, and the Euler equation

$$p_tC_t^{\theta-1} = \mathbb{E}_t[\beta C_{t+1}^{\theta-1}(p_{t+1} + d_{t+1})]$$

becomes, for the price-dividend ratio $y_t = p_t/d_t$,

$$y_t = \mathbb{E}_t\bigl[\beta e^{\theta x_{t+1}}(1 + y_{t+1})\bigr].$$

For $i \ge 1$ let $b_i = \theta\rho(1 - \rho^i)/(1 - \rho)$ and

$$a_i = \theta\bar x\,i + \frac{\theta^2\eta^2\sigma^2}{2(1 - \rho)^2}\Bigl[i - \frac{2\rho(1 - \rho^i)}{1 - \rho} + \frac{\rho^2(1 - \rho^{2i})}{1 - \rho^2}\Bigr].$$

Burnside (1998) shows that the non-explosive solution to this equation is of the form

$$y_t = g(x_t, \sigma) = \sum_{i=1}^\infty\beta^i e^{a_i + b_i(x_t - \bar x)} .$$

The source (Section 5.3, after Burnside (1998)) writes this as equation (9) and attributes to Burnside that it is *the* non-explosive solution. The page assumes $0 < \beta < 1$, $\theta < 1$ and $\theta \ne 0$.

## Depends on

None.

## Proof depends on

- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)
- [Tonelli's theorem for lower integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- S. Schmitt-Grohé and M. Uribe, "Solving dynamic general equilibrium models using a second-order approximation to the policy function", *Journal of Economic Dynamics and Control* 28:755–775, 2004, <https://doi.org/10.1016/S0165-1889(03)00043-5>, Section 5.3, equation (9) and footnote 14 (printed pp.769–770).
- C. Burnside, "Solving asset pricing models with Gaussian shocks", *Journal of Economic Dynamics and Control* 22:329–340, 1998.
