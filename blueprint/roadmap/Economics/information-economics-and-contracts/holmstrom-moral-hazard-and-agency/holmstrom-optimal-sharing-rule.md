# Holmström optimal risk-sharing rule under moral hazard

At an interior solution of the risk-averse moral-hazard problem where the first-order approach is valid, the inverse marginal utility of the optimal wage is an affine function of the effort likelihood ratio $f_a(y \mid a^*) / f(y \mid a^*)$ with strictly positive incentive multiplier.

Consider a [Holmström moral-hazard problem](risk-averse-principal-agent-moral-hazard-model.md) with interior optimal effort $a^* \in (\underline{a}, \bar{a})$ satisfying $c'(a^*) > 0$ and first-order stochastic dominance $F_a(y \mid a^*) \le 0$ (strictly negative on a non-null subset of $Y$), strictly concave $C^2$ agent utility $u$, and suppose the [first-order approach](monotone-likelihood-ratio-and-first-order-approach.md) is valid.

**Theorem (Holmström 1979, Equation (7) and Proposition 1).** At an interior optimal contract $w^* : Y \to W$ implementing $a^*$, there exist Lagrange multipliers $\lambda > 0$ (on IR) and $\mu > 0$ (on first-order IC) such that for almost every $y \in Y$,

$$
\frac{1}{u'\bigl(w^*(y)\bigr)} = \lambda + \mu \frac{f_a(y \mid a^*)}{f(y \mid a^*)}.
$$

In contrast to first-best full insurance (where $w^*(y)$ is constant and $\mu = 0$), moral hazard strictly forces $\mu > 0$ and exposes the risk-averse agent to outcome risk whenever $f_a(y \mid a^*) / f(y \mid a^*)$ varies with $y$.

**Proof sketch.** Forming the Lagrangian with multipliers $\lambda$ on IR and $\mu$ on first-order IC,

$$
\mathcal{L} = \int_Y \bigl[(y - w(y)) f(y \mid a^*) + \lambda u(w(y)) f(y \mid a^*) + \mu u(w(y)) f_a(y \mid a^*)\bigr]\, dy,
$$

and setting the pointwise derivative with respect to $w(y)$ to zero divides out $f(y \mid a^*) > 0$ and gives $1 / u'(w^*(y)) = \lambda + \mu f_a(y \mid a^*) / f(y \mid a^*)$. Taking expectations gives $\lambda = \mathbb{E}[1/u'(w^*)] > 0$ (since $\mathbb{E}[f_a / f] = 0$), and $\mu > 0$ follows because $\mu \le 0$ would make $w^*(y)$ constant or decreasing in $f_a / f$, implying $\int u(w^*) f_a \le 0 < c'(a^*)$ (Holmström Proposition 1).

## Depends on

- [Holmström risk-averse moral-hazard principal–agent problem](risk-averse-principal-agent-moral-hazard-model.md)
- [Monotone likelihood ratio, CDFC, and validity of the first-order approach](monotone-likelihood-ratio-and-first-order-approach.md)

## Proof depends on

- [Monotone likelihood ratio, CDFC, and validity of the first-order approach](monotone-likelihood-ratio-and-first-order-approach.md)
- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../Analysis/convex-analysis-and-variations/karush-kuhn-tucker-inequality.md)

## Sources

- Bengt Holmström, "Moral Hazard and Observability", *The Bell Journal of Economics* 10(1):74–91, 1979, [doi:10.2307/3003320](https://doi.org/10.2307/3003320), Section 2, Equation (7) and Proposition 1 (pp. 77–78).
- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 5, Section 5.1 (pp. 191–203).
