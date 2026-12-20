# Ironed virtual valuation

Let $h > 0$ and let $f$ be a probability density on $[0, h]$, so $\int_0^h f = 1$, with $f > 0$ throughout $[0, h]$; write $F$ for its distribution function and $\varphi(v) = v - (1 - F(v))/f(v)$ for its [virtual valuation](../optimal-auctions-and-virtual-valuations/virtual-value.md). An *ironed virtual valuation* for $f$ is a function $\bar\varphi$, nondecreasing on $[0, h]$, whose density-weighted tail integrals dominate those of $\varphi$,

$$\int_v^h \bar\varphi(t) f(t)\,dt \ \ge\ \int_v^h \varphi(t) f(t)\,dt \qquad (v \in [0, h]),$$

with equality at $v = 0$, and which is locally constant relative to $[0, h]$ at every $v \in [0, h]$ where this inequality is strict: there is $\varepsilon > 0$ with $\bar\varphi(t) = \bar\varphi(v)$ for all $t \in [0, h]$ with $|t - v| < \varepsilon$.

## Related topics

- [Revenue Curve](revenue-curve.md): for a prior on finitely many values, the piecewise-linear revenue curve on the tail quantiles.
- [Ironed Slope](ironed-slope.md): for such a prior, the ironed virtual value of a listed value as the slope of the least concave majorant of the revenue curve between adjacent tail quantiles.

## Sources

- R. B. Myerson, "Optimal auction design", *Mathematics of Operations Research* 6(1) (1981), 58–73: Section 6, (6.1)–(6.5), with zero revision effects and $a_i = 0$. Myerson works with a lower quantile and the convex hull $G_i$ of the cumulative integral $H_i$; reversing the quantile and negating the cumulative integral gives the tail formulation above.
