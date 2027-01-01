# Giraud-Quah homothetic behavior through aggregation

When households differ by a rescaling of income and the distribution of the rescaling parameter is flat, aggregate demand is almost homothetic, with an explicit bound in terms of the total variation of the distribution.

**Setting.** Let $f:\mathbb{R}^n_{++}\times(0,\infty)\to\mathbb{R}^n_+$ be measurable in income and satisfy $p\cdot f(p,y)=y$. Household $\beta\in\mathbb{R}$ has demand $x^{\beta}(p,m)=e^{\beta}f(p,e^{-\beta}m)$, and $\beta$ has a density $g$ of bounded total variation $V(g)$. Aggregate demand at common income $m>0$ is

$$
F(p,m)=\int_{\mathbb{R}}e^{\beta}f\bigl(p,e^{-\beta}m\bigr)\,g(\beta)\,d\beta .
$$

**Theorem (Giraud and Quah 2003).** For all $p\in\mathbb{R}^n_{++}$, $m>0$ and $\lambda>0$,

$$
\bigl\lVert F(p,\lambda m)-\lambda F(p,m)\bigr\rVert_1\le\frac{\lambda\,m\,\lvert\log\lambda\rvert\,V(g)}{\min_ip_i}.
$$

The degree-one homogeneity error is small for densities with small total variation. If a sequence of such demands converges pointwise at every price–income pair and $V(g)$ tends to zero, its limit is homogeneous of degree one in income.

## Depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

None.

## Sources

- [Giraud and Quah (2003), Homothetic or Cobb-Douglas behavior through aggregation, Contributions to Theoretical Economics 3](https://doi.org/10.2202/1534-5971.1058)
