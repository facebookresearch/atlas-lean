# A tilted discrimination-free price is at least the portfolio-weighted price

In the setting of the [covariance form of a tilted discrimination-free price](covariance-form-of-a-tilted-discrimination-free-price.md), suppose $D$ is real, $\beta > 0$, and $\mu(x, d) \ge 0$ is nondecreasing in $d$ for every $x$. Then

$$\pi(x) \ge \mathbb E[\mu(x, D)] = h(x).$$

## Depends on

- [Covariance form of a tilted discrimination-free price](covariance-form-of-a-tilted-discrimination-free-price.md): $\pi(x)$, $w$ and $h(x)$.

## Proof depends on

- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): by the covariance form it suffices that $\operatorname{Cov}(\mu(x, D), w(D)) \ge 0$. Here $\zeta(t) = \mathbb E[\mu(X, t)]$ is nondecreasing, so $w$ is nondecreasing as $\beta > 0$. With $f = \mu(x, \cdot)$, $g = w$ and $P_D$ the law of $D$, the function $(f(s) - f(t))(g(s) - g(t))$ is nonnegative and integrable for $P_D \otimes P_D$, and integrating it first in $t$ and then in $s$ gives $2\operatorname{Cov}(f(D), g(D)) \ge 0$.

## Sources

- M. Lindholm, R. Richman, A. Tsanakas and M. V. Wüthrich, "Discrimination-free insurance pricing", *ASTIN Bulletin* 52(1):55–89, 2022, <https://doi.org/10.1017/asb.2021.23>, Section 4, the display after (4.4). The first-order approximation (4.5) is not part of this page.
