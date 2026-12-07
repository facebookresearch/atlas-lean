# Second-order approximation of the Burnside price-dividend ratio

In the [Burnside asset-pricing model](price-dividend-ratio-in-the-burnside-asset-pricing-model.md), let $q = \beta e^{\theta\bar x}$ and assume $q < 1$.
Then the price-dividend ratio $g(x, \sigma)$ is twice continuously differentiable near $(\bar x, 0)$. Its first derivative in $\sigma$ and its cross
derivative vanish there, $g_\sigma(\bar x, 0) = g_{x\sigma}(\bar x, 0) = 0$, as
[the volatility terms vanish to first order in the state](vanishing-first-order-volatility-terms.md) predicts. Its second-order expansion

$$g(x, \sigma) \approx g(\bar x, 0) + g_x(x - \bar x) + \tfrac12 g_{xx}(x - \bar x)^2 + \tfrac12 g_{\sigma\sigma}\sigma^2$$

has the coefficients

$$g(\bar x, 0) = \frac{q}{1 - q},\qquad g_x = \frac{\theta\rho\,q}{(1 - q)(1 - \rho q)},\qquad g_{xx} = \Bigl(\frac{\theta\rho}{1 - \rho}\Bigr)^2\Bigl[\frac{q}{1 - q} - \frac{2\rho q}{1 - \rho q} + \frac{\rho^2q}{1 - \rho^2q}\Bigr],$$

$$g_{\sigma\sigma} = \Bigl(\frac{\theta\eta}{1 - \rho}\Bigr)^2\Bigl[\frac{q}{(1 - q)^2} + \Bigl(\frac{\rho^2}{1 - \rho^2} - \frac{2\rho}{1 - \rho}\Bigr)\frac{q}{1 - q} + \frac{2\rho^2}{1 - \rho}\cdot\frac{q}{1 - \rho q} - \frac{\rho^4}{1 - \rho^2}\cdot\frac{q}{1 - \rho^2q}\Bigr].$$

*Proof.* Write $a_i = \theta\bar xi + \sigma^2c_i$ with $c_i = \frac{\theta^2\eta^2}{2(1 - \rho)^2}d_i$ and $d_i = \sum_{m=1}^i(1 - \rho^m)^2 \le 4i$. Choose
$\sigma_0 > 0$ with $\bar q(\sigma_0) < 1$ and a bound $B$ on $|x - \bar x|$. On this neighborhood the series of $g$ and of its derivatives up to second
order are dominated by a constant times $i^2\bar q(\sigma_0)^i$, so they converge uniformly and may be differentiated term by term. At
$(\bar x, 0)$ the $i$-th term equals $q^i$ and has $\partial_\sigma$-factor $2\sigma c_i = 0$. Hence $g_\sigma = g_{x\sigma} = 0$, $g = \sum q^i$,
$g_x = \sum q^ib_i$, $g_{xx} = \sum q^ib_i^2$ and $g_{\sigma\sigma} = \sum q^i\,2c_i$. With $b_i = \frac{\theta\rho}{1 - \rho}(1 - \rho^i)$, the identities
$\sum_iq^i = \frac{q}{1 - q}$, $\sum_iq^i\rho^{ki} = \frac{\rho^kq}{1 - \rho^kq}$ and $\sum_iiq^i = \frac{q}{(1 - q)^2}$ applied to
$(1 - \rho^i)$, $(1 - \rho^i)^2$ and

$$d_i = i - \frac{2\rho(1 - \rho^i)}{1 - \rho} + \frac{\rho^2(1 - \rho^{2i})}{1 - \rho^2}$$

give the four formulas.
For $g_{\sigma\sigma}$ the terms in $\frac{q}{1 - \rho q}$ and $\frac{q}{1 - \rho^2q}$ come from

$$-\frac{2\rho}{1 - \rho}\bigl(\frac{q}{1 - q} - \frac{\rho q}{1 - \rho q}\bigr)$$

and

$$\frac{\rho^2}{1 - \rho^2}\bigl(\frac{q}{1 - q} - \frac{\rho^2q}{1 - \rho^2q}\bigr).$$

$\square$

## Worked example (numerical)

These numbers were reproduced by this page's own computation from the formulas above. Benchmark calibration: $\beta = 0.95$, $\theta = -1.5$,
$\rho = -0.139$, $\bar x = 0.0179$, $\eta = 0.0348$, $\sigma = 1$. It gives

$$y_t \approx 12.30 + 2.27(x_t - \bar x) + \tfrac12\,0.42\,(x_t - \bar x)^2 + \tfrac12\,0.35\,\sigma^2 ,$$

so the constant term is $f_0 = g(\bar x, 0) + \tfrac12 g_{\sigma\sigma} = 12.48$.

| Calibration | $f_0$ | $f_1 = g_x$ | $f_2 = g_{xx}$ |
|---|---|---|---|
| Benchmark | 12.48 | 2.27 | 0.42 |
| $\theta = -10$ | 4.79 | 4.83 | 6.07 |
| $\rho = 0.9$ | 22.02 | −99.07 | 976.84 |

The source compares its numbers with those of a fixed-point procedure from the literature (its Table 1, quoted from Collard and Juillard,
2001b). Those third-party numbers are not stated here. Its Fig. 1 reports a maximum relative error of $|y_{2nd}/y_{exact} - 1|$ of order $10^{-3.4}$
for $x - \bar x \in [-0.1, 0.1]$ and $\sigma \in [0, 1]$, with the exact series truncated at $i = 1000$. On a grid of 21 by 11 points over that range this
page's computation gives $4.5\times10^{-4} = 10^{-3.35}$. This is a numerical observation, not a bound.

## Depends on

- [Price-dividend ratio in the Burnside asset-pricing model](price-dividend-ratio-in-the-burnside-asset-pricing-model.md)

## Informally uses

- [Volatility terms vanish to first order in the state](vanishing-first-order-volatility-terms.md): the comparison with Theorem 1.

## Proof depends on

None.

## Sources

- S. Schmitt-Grohé and M. Uribe, "Solving dynamic general equilibrium models using a second-order approximation to the policy function", *Journal of Economic Dynamics and Control* 28:755–775, 2004, <https://doi.org/10.1016/S0165-1889(03)00043-5>, Section 5.3, equation (10), Table 1 and Fig. 1 (printed pp.770–773).
