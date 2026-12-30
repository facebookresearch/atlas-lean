# Cubic remainder for a holomorphic function on a disc

Let $c\in\mathbb C$, $r>0$ and $M\ge 0$. Suppose that $f$ is holomorphic on the open
disc $D=\{u\in\mathbb C:|u-c|<r\}$ and that $|f^{(3)}(u)|\le M$ for every $u\in D$.
For every $w\in\mathbb C$ with $|w|<r$,

$$
\left|f(c+w)-f(c)-f'(c)w-\frac{f''(c)}{2}w^2\right|
\le \frac{M}{6}|w|^3.
$$

This includes $w=0$ and $M=0$. There is no assumption on the boundary of the disc.

## Depends on

- [Holomorphic function](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Complex derivative at a point](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/complex-derivative.md)

## Proof depends on

- [Holomorphic functions are infinitely differentiable](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/holomorphic-is-infinitely-differentiable.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), with a real parameter and complex values.
- [Taylor's theorem with the Lagrange remainder](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md), for a real-valued function on $[0,1]$.

## Expansion

Separate the derivatives along a complex segment from the choice of a real projection
that preserves the magnitude of the remainder.

## Sources

The bound is derived here. The holomorphy and derivative conventions are those of the
definitions above.
