# Unique supply function equilibrium with private information

In the [linear-normal supply function market](linear-normal-supply-function-market.md), let $\lambda > 0$,
$-(n - 1)^{-1} < \rho < 1$ and $\sigma_\varepsilon^2/\sigma_\theta^2 < \infty$, and put

$$M = \frac{n\rho\,\sigma_\varepsilon^2}{(1 - \rho)\bigl(\sigma_\varepsilon^2 + (1 + (n - 1)\rho)\sigma_\theta^2\bigr)},$$

$$g(c; M) = \lambda\beta(n - 1)(1 + M)\,c^2 + \Bigl((\beta + \lambda)(1 + M) + (n - 1)\bigl(\tfrac{\lambda M}{n} - \beta\bigr)\Bigr)c + \frac{(\beta + \lambda)M}{\beta n} - 1 .$$

Then there is exactly one SFE. It is given by

$$X(s_i, p) = \frac{p - \mathbb{E}[\theta_i \mid s_i, p]}{d + \lambda}, \qquad d = \bigl(\beta^{-1} + (n - 1)c\bigr)^{-1},$$

where $c = \partial X/\partial p$ is the largest real root of $g(\cdot\,; M)$, and $\mathbb{E}[\theta_i \mid s_i, p]$ is the
conditional expectation of $\theta_i$ given $s_i$ and the market-clearing price. Moreover
$a = -\partial X/\partial s_i > 0$, $0 < d < \beta n$, $1 + M > 0$ and $c > -M/((1 + M)\beta n)$.

Given rivals' schedules $b - a s_j + c p$, the price is informationally equivalent to $h_i = \beta a \sum_{j \neq i} s_j$,
so $\mathbb{E}[\theta_i \mid s_i, p]$ is the conditional mean of $\theta_i$ given the jointly normal pair $(s_i, h_i)$;
when the other sellers use these schedules and $1 + \beta(n - 1)c > 0$, the market-clearing condition
$p = \alpha - \beta\bigl(x_i + \sum_{j \neq i}(b - a s_j + c p)\bigr)$ for seller $i$'s output $x_i$ solves to the residual
inverse demand $p = I_i - d\,x_i$, with $d$ as above and $I_i = d\bigl(\alpha/\beta - (n - 1)b + a\sum_{j \neq i} s_j\bigr)$. Then
seller $i$'s expected profit given $s_i$ and $I_i$ is

$$(I_i - \mathbb{E}[\theta_i \mid s_i, p])\,x_i - (d + \lambda/2)\,x_i^2,$$

where the conditional mean does not depend on $x_i$ because
$I_i$ and $p$ carry the same information. When $2d + \lambda > 0$ this is a concave quadratic; completing the square, its
maximizer solves $I_i - \mathbb{E}[\theta_i \mid s_i, p] = (2d + \lambda)x_i$, that is $p - \mathbb{E}[\theta_i \mid s_i, p] = (d + \lambda)x_i$,
while when $2d + \lambda < 0$ the profit is unbounded above over outputs $x_i \in \mathbb{R}$, so there is no best
response. Matching the coefficients of this first-order condition with the conjectured schedule gives
$c = (d + \lambda)^{-1} - M(1 + \beta n c)/(\beta n)$, equivalently $g(c; M) = 0$.

Only the largest root is an equilibrium. First,

$$1 + M = (1 + (n-1)\rho)(\sigma_\varepsilon^2 + (1 - \rho)\sigma_\theta^2)
/ \bigl((1 - \rho)(\sigma_\varepsilon^2 + (1 + (n-1)\rho)\sigma_\theta^2)\bigr) > 0,$$

so $g$ has positive leading coefficient. At
$c_0 = -M/((1 + M)\beta n)$ a direct computation gives $g(c_0; M) = -(M + n)/((1 + M)n) < 0$, as $M + n > n - 1 > 0$; so $g$
has one root on each side of $c_0$. The coefficient identity rewrites as

$$\frac{1}{d + \lambda} = \frac{(1 + M)\beta n c + M}{\beta n},$$

so a root $c < c_0$ has $d + \lambda < 0$ and hence $2d + \lambda < -\lambda < 0$, violating the second-order condition,
while the root $c > c_0$ has $c > -1/(\beta n)$ (because $M/(1 + M) < 1$), hence $1 + \beta(n-1)c > 0$, $d > 0$ and
$2d + \lambda > 0$.

Proposition 1(i) of the source also states that $c$ decreases in $\lambda$ and in $M$, ranging from $-(\beta n)^{-1}$ to
$\infty$ as $M$ ranges from $\infty$ to $-1$; this page leaves those clauses out.

## Depends on

- [Linear-normal supply function market](linear-normal-supply-function-market.md)

## Proof depends on

The proof uses the definitions of the linear-normal supply function market, listed under Depends on, together with:

- [Gaussian conditioning (Schur complement)](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/cond-distrib-multivariate-gaussian.md)

## Sources

- X. Vives, "Strategic supply function competition with private information", *Econometrica* 79(6):1919–1966, 2011, <https://doi.org/10.3982/ECTA8126>, Proposition 1(i), pp. 1925–1926, and its proof in the Appendix (the conditional expectation from the
  projection theorem for normal variables, the coefficients $a$, $b$, and the quadratic $g(c; M)$ with its largest root
  as the root compatible with the second-order condition $2d + \lambda > 0$), pp. 1953–1955.
