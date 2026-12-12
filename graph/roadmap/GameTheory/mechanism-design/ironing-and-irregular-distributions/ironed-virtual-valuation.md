# Ironed virtual valuation

Let $h > 0$ and let $f$ be a probability density on $[0, h]$, so $\int_0^h f = 1$, with $f > 0$ throughout $[0, h]$; write $F$ for its distribution function and $\varphi(v) = v - (1 - F(v))/f(v)$ for its [virtual valuation](../optimal-auctions-and-virtual-valuations/virtual-value.md). An *ironed virtual valuation* for $f$ is a function $\bar\varphi$, nondecreasing on $[0, h]$, whose density-weighted tail integrals dominate those of $\varphi$,

$$\int_v^h \bar\varphi(t) f(t)\,dt \ \ge\ \int_v^h \varphi(t) f(t)\,dt \qquad (v \in [0, h]),$$

with equality at $v = 0$, and which is locally constant relative to $[0, h]$ at every $v \in [0, h]$ where this inequality is strict: there is $\varepsilon > 0$ with $\bar\varphi(t) = \bar\varphi(v)$ for all $t \in [0, h]$ with $|t - v| < \varepsilon$.

## Remarks

The source's claims beyond the statement above. For a prior on finitely many values $v_1 < \cdots < v_m$, the revenue curve through the points $(0, 0)$ and $(q_j, v_j q_j)$, where $q_j$ is the probability of a value at least $v_j$, and the ironed virtual value of $v_j$ as the slope of the least concave majorant of the revenue curve between $q_{j+1}$ and $q_j$: see [Revenue Curve](revenue-curve.md) and [Ironed Slope](ironed-slope.md).

## Sources

- R. B. Myerson, "Optimal auction design", *Mathematics of Operations Research* 6(1) (1981), 58–73: Section 6, (6.1)–(6.5), with zero revision effects. Myerson works with a lower quantile and the convex hull $G_i$ of the cumulative integral $H_i$; reversing the quantile and negating the cumulative integral gives the tail formulation above.
