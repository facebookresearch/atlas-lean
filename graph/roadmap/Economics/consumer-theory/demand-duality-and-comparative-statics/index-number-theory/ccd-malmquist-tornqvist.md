# Caves-Christensen-Diewert Malmquist-Tornqvist theorem

When the two periods' input distance functions are translog with common second-order coefficients, the geometric mean of the base-period and comparison-period Malmquist input quantity indexes equals the Törnqvist input quantity index computed from observed cost shares.

**Setting.** For $t\in\{0,1\}$ let $D^t(y,x)$ be an input distance function, linearly homogeneous and differentiable in $x\in\mathbb{R}^N_{++}$, and let $y^t$ be the observed output (or utility) level. Assume $z\mapsto\ln D^t(y^t,e^z)$ is a quadratic function of $z\in\mathbb{R}^N$ whose Hessian $\Gamma$ does not depend on $t$. Let $w^t\in\mathbb{R}^N_{++}$ and let $x^t\in\mathbb{R}^N_{++}$ minimize $w^t\cdot x$ subject to $D^t(y^t,x)\ge 1$, with $D^t(y^t,x^t)=1$ and cost shares $s_n^t=w_n^tx_n^t/w^t\cdot x^t$. The Malmquist indexes are $Q^t=D^t(y^t,x^1)/D^t(y^t,x^0)$.

**Theorem (Caves, Christensen and Diewert 1982).** 

$$
\tfrac12\ln Q^0+\tfrac12\ln Q^1=\sum_{n=1}^N\tfrac12\left(s_n^0+s_n^1\right)\ln\frac{x_n^1}{x_n^0}.
$$

The same argument with output distance functions, linearly homogeneous in outputs and with output bundles that maximize revenue at observed output prices, gives the output version, and the two versions together give the productivity version.

**Proof idea.** With $h^t(z)=\ln D^t(y^t,e^z)$ and $\Delta=\ln x^1-\ln x^0$, exact second-order expansion gives $h^0(z^1)-h^0(z^0)=\nabla h^0(z^0)\cdot\Delta+\frac12\Delta^\top\Gamma\Delta$ and $h^1(z^1)-h^1(z^0)=\nabla h^1(z^1)\cdot\Delta-\frac12\Delta^\top\Gamma\Delta$. Cost minimization and Euler's identity give $\nabla h^t(z^t)=s^t$.

## Depends on

- [Economic price and quantity indexes](economic-price-quantity-index.md)
- [Shephard distance functions](../../../producer-theory/production-duality-and-efficiency/production-and-profit-duality/shephard-distance-functions.md)
- [Bilateral index number formulas](bilateral-index-formulas.md)

## Proof depends on

- [Tornqvist index is exact for translog](diewert-tornqvist-exact-translog.md)

## Sources

- [Caves, Christensen and Diewert (1982), The Economic Theory of Index Numbers and the Measurement of Input, Output, and Productivity, Econometrica 50, 1393–1414](https://doi.org/10.2307/1913388)
