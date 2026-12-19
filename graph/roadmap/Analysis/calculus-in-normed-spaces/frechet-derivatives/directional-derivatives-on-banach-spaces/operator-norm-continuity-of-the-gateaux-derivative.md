# Operator-norm continuity of the Gâteaux derivative at one point

Let $X,Y$ be real Banach spaces, $U\subseteq X$ open, and $f:U\to Y$ Gâteaux differentiable on $U$. Assume the derivatives $D_G f(z)$ belong to the bounded linear maps $X\to Y$ and, for one fixed $x\in U$,

$$\lim_{z\to x}\|D_G f(z)-D_G f(x)\|_{\mathrm{op}}=0.$$

Then $f$ is Fréchet differentiable at $x$, with derivative $D_G f(x)$. In other words, with $h\ne0$ tending to zero,

$$\frac{\|f(x+h)-f(x)-D_G f(x)h\|}{\|h\|}\longrightarrow0.$$

## Depends on

- [Gâteaux derivative on an open subset of a Banach space](gateaux-derivative-on-a-banach-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Fréchet derivative at a point](../derivative-at-a-point.md)

## Proof depends on

- [Mean-value estimate from Gâteaux derivatives along a segment](mean-value-estimate-from-gateaux-derivatives.md): for $r(h)=f(x+h)-f(x)-D_G f(x)h$, bound its increment by $\|h\|\sup_{0\le t\le1}\|D_G f(x+th)-D_G f(x)\|$. The directional derivative of the subtracted linear term is itself.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): openness keeps the segment inside the domain for small increments; continuity at its starting point bounds the displayed supremum uniformly.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=13), §13.3, Theorem 13.11 and remainder (13.16), printed p. 390; Definition 13.5, pp. 386–387.
