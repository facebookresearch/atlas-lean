# Rybczynski effects of the correlation and the mean of endowments

In the [Ohnsorge–Trefler model of trade with two-attribute heterogeneous workers](two-attribute-sorting-model.md), let worker types $(s, l)$ be bivariate normal with means $(\mu, 0)$, unit standard deviations $\sigma_s = \sigma_l = 1$ and correlation $\rho \in (-1, 1)$. Hold product prices $p(i)$ fixed, and suppose the sorting rule assigns each $s$ a single industry $i(s)$ with $s \mapsto i(s)$ strictly increasing. With a continuum of industries, output is measured per unit of $s$, as in the source: the output of industry $i(s)$ is

$$Y(i(s)) = \mathbb E\bigl(e^l \mid s\bigr)\,e^{t(s, i(s))}\,f_s(s),$$

where $f_s$ is the density of $s$. Write $s^* = s - \mu$.

**Theorem.**

1. $\ln Y(i(s)) = t(s, i(s)) + \rho s^* + \tfrac12(1 - \rho^2) - \tfrac12(s^*)^2 - \ln(\sqrt{2\pi})$.
2. Its partial derivatives at fixed $s$ are

    $$\frac{\partial\ln Y(i(s))}{\partial\rho} = s^* - \rho, \qquad \frac{\partial\ln Y(i(s))}{\partial\mu} = s^* - \rho.$$

3. Let $\bar s = \mu + \rho$. An increase in $\rho$, and also an increase in $\mu$, raises the output of every industry $i > i(\bar s)$ and lowers that of every industry $i < i(\bar s)$ in the range of $i(\cdot)$.


## Depends on

- [Ohnsorge–Trefler model of trade with two-attribute heterogeneous workers](two-attribute-sorting-model.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- F. Ohnsorge and D. Trefler, "Sorting it out: international trade with heterogeneous workers", *Journal of Political Economy* 115(5):868–892, 2007, <https://doi.org/10.1086/523657>: Section VI.A, Theorem 1 with equation (7); Section VIII, Theorem 4; Appendix B, equations (B1)–(B2) (output under normality). The source differentiates with $\sigma_s = \sigma_l = 1$ and defines the thresholds $s^\rho = s^\mu = \mu + \rho$. This page uses the source's normalization $\sigma_s = \sigma_l = 1$. (Read in the published version.)
- The trade theorems of the source, Theorems 2, 3 and 5, which need existence of a world equilibrium and its comparison with autarky prices, are not stated here.
