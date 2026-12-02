# Rybczynski effects of the correlation and the mean of endowments

In the [Ohnsorge–Trefler model of trade with two-attribute heterogeneous workers](two-attribute-sorting-model.md), let worker types $(s, l)$ be bivariate normal with means $(\mu, 0)$, standard deviations $\sigma_s, \sigma_l > 0$ and correlation $\rho \in (-1, 1)$. Hold product prices $p(i)$ fixed, and suppose the sorting rule assigns each $s$ a single industry $i(s)$ with $s \mapsto i(s)$ strictly increasing. With a continuum of industries, output is measured per unit of $s$, as in the source: the output of industry $i(s)$ is

$$Y(i(s)) = \mathbb E\bigl(e^l \mid s\bigr)\,e^{t(s, i(s))}\,f_s(s),$$

where $f_s$ is the density of $s$. Write $s^* = (s - \mu)/\sigma_s$.

**Theorem.**

1. $\ln Y(i(s))$ ${}= t(s, i(s)) + \sigma_l\rho s^* + \tfrac12\sigma_l^2(1 - \rho^2)$ ${}- \tfrac12(s^*)^2 - \ln\bigl(\sqrt{2\pi}\,\sigma_s\bigr)$.
2. Its partial derivatives at fixed $s$ are

    $$\frac{\partial\ln Y(i(s))}{\partial\rho} = \sigma_l\bigl(s^* - \sigma_l\rho\bigr), \qquad \frac{\partial\ln Y(i(s))}{\partial\mu} = \frac{1}{\sigma_s}\bigl(s^* - \sigma_l\rho\bigr).$$

3. Let $\bar s = \mu + \sigma_s\sigma_l\rho$. An increase in $\rho$, and also an increase in $\mu$, raises the output of every industry $i > i(\bar s)$ and lowers that of every industry $i < i(\bar s)$ in the range of $i(\cdot)$. With $\sigma_s = \sigma_l = 1$, as in the source, $\bar s = \mu + \rho$.

**Proof.** (1) Under bivariate normality, $s$ is normal with mean $\mu$ and standard deviation $\sigma_s$, so $\ln f_s(s) = -\tfrac12(s^*)^2 - \ln(\sqrt{2\pi}\sigma_s)$. Given $s$, $l$ is normal with mean $\sigma_l\rho s^*$ and variance $\sigma_l^2(1 - \rho^2)$, so the moment-generating function of a normal variable gives

$$\mathbb E(e^l \mid s) = \exp\bigl(\sigma_l\rho s^* + \tfrac12\sigma_l^2(1 - \rho^2)\bigr).$$

Taking logs of the definition of $Y(i(s))$ gives (1).

(2) At fixed prices and fixed $s$, the industry $i(s)$ and $t(s, i(s))$ do not depend on $\rho$ or $\mu$. Differentiating (1) in $\rho$ gives $\sigma_ls^* - \sigma_l^2\rho$. Since $\partial s^*/\partial\mu = -1/\sigma_s$, differentiating in $\mu$ gives $-\sigma_l\rho/\sigma_s + s^*/\sigma_s$.

(3) Both derivatives have the sign of $s^* - \sigma_l\rho$, which is positive exactly when $s > \bar s$. Since $i(\cdot)$ is strictly increasing, an industry $i = i(s)$ in its range has $i > i(\bar s)$ exactly when $s > \bar s$.

## Depends on

- [Ohnsorge–Trefler model of trade with two-attribute heterogeneous workers](two-attribute-sorting-model.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- F. Ohnsorge and D. Trefler, "Sorting it out: international trade with heterogeneous workers", *Journal of Political Economy* 115(5):868–892, 2007, <https://doi.org/10.1086/523657>: Section VI.A, Theorem 1 with equation (7); Section VIII, Theorem 4; Appendix B, equations (B1)–(B2) (output under normality). The source differentiates with $\sigma_s = \sigma_l = 1$ and defines the thresholds $s^\rho = s^\mu = \mu + \rho$. The page keeps $\sigma_s, \sigma_l$ general, which gives the threshold $\mu + \sigma_s\sigma_l\rho$, and writes the computation out. (Read in the published version.)
- The trade theorems of the source, Theorems 2, 3 and 5, which need existence of a world equilibrium and its comparison with autarky prices, are not stated here.
