# Armstrong generic exclusion in multiproduct nonlinear pricing

With several products and a convex set of multidimensional types, a profit-maximizing monopolist always leaves a positive mass of consumers unserved, in contrast to one-dimensional screening where exclusion depends on the distribution.

**Setting.** There are $n\ge2$ products. Types lie in a closed convex set $\Theta\subset\mathbb{R}^n_+$ with nonempty interior and are distributed with a density bounded above and bounded away from zero on $\Theta$. A consumer of type $\theta$ buying bundle $q\in\mathbb{R}^n_+$ at tariff $T(q)$ gets $u(q,\theta)-T(q)$, where $u(0,\theta)=0$, $u(q,\cdot)$ is convex and homogeneous of degree one in $\theta$, and $u$ is continuous. The outside option is $0$. The firm's cost $c(q)\ge0$ is such that the optimal tariff yields strictly positive profit.

**Exclusion criterion.** Let $T$ be an optimal tariff with finite expected profit. If scaling it to $(1+\varepsilon)T$ would increase expected profit by $a\varepsilon+o(\varepsilon)$ for some $a>0$ whenever the excluded set under $T$ has measure zero, then the excluded set under $T$ has positive measure. To obtain Armstrong's primitive theorem, state his boundary, valuation, and regularity hypotheses and establish this profit variation under them.

## Expansion

- By homogeneity, under the tariff $(1+\varepsilon)T$ type $\theta$ behaves as type $\theta/(1+\varepsilon)$ does under $T$.
- Raising the tariff by the factor $1+\varepsilon$ raises revenue from retained consumers by order $\varepsilon$ times profit.
- If the excluded set had measure zero, convexity of $\Theta$ and $n\ge2$ make the mass of newly excluded types of order $\varepsilon^n$, so the deviation is profitable.

## Depends on

- [One-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md)

## Proof depends on

- [One-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md)

## Sources

- [Armstrong (1996), Multiproduct Nonlinear Pricing, Econometrica 64, 51](https://doi.org/10.2307/2171924)
