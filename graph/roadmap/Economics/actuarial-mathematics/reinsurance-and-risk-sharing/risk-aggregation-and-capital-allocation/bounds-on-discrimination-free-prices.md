# Bounds on discrimination-free prices

In the setting of the [discrimination-free insurance price](discrimination-free-insurance-price.md), fix a version of $\mu(x, d) = \mathbb E[Y \mid X = x, D = d]$, let $P_D$ be the law of $D$, and for each $x$ let $h^{(-)}(x)$ and $h^{(+)}(x)$ be the $P_D$-essential infimum and supremum of $d \mapsto \mu(x, d)$. Let $P^*(d)$ be a weighting distribution absolutely continuous with respect to $P_D$ (for example $P_D$ itself), and let $x$ be such that $d \mapsto \mu(x, d)$ is $P^*(d)$-integrable. Then

$$h^{(-)}(x) \le h^*(x) = \int_d \mu(x, d)\, dP^*(d) \le h^{(+)}(x).$$

If moreover $h^{(-)}$, $h^*$ and $h^{(+)}$ are measurable, the displayed bounds hold for every $x$, and $h^{(-)}(X)$, $h^*(X)$ and $h^{(+)}(X)$ are integrable, then $\mathbb E[h^{(-)}(X)] \le \mathbb E[h^*(X)] \le \mathbb E[h^{(+)}(X)]$.

## Depends on

- [Discrimination-free insurance price](discrimination-free-insurance-price.md): $\mu(x, d)$, the weighting distribution and $h^*$.

## Proof depends on

- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): $h^{(-)}(x) \le \mu(x, d) \le h^{(+)}(x)$ for $P_D$-almost every $d$, hence for $P^*(d)$-almost every $d$; integrating against $P^*(d)$ (changing $\mu(x, \cdot)$ on that null set, which does not change the integral) gives the first display, and integrating that in $x$ against the law of $X$ gives the second.

## Sources

- M. Lindholm, R. Richman, A. Tsanakas and M. V. Wüthrich, "Discrimination-free insurance pricing", *ASTIN Bulletin* 52(1):55–89, 2022, <https://doi.org/10.1017/asb.2021.23>, Section 2.2 (the prices $h^{(+)}$ and $h^{(-)}$, there defined as the supremum and infimum of $h^*$ over weighting distributions and identified with the essential supremum and infimum over $d$, and the inequalities following them for $h^*$). The companion bounds for $\mathbb E[Y]$ and the unawareness price in that passage are not part of this page.
