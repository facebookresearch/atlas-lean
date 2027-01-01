# The integral of a polynomial times an exponential on the unit interval

Let $n\ge0$ be an integer, let $f$ be a complex polynomial of degree at most $n$, and let $z\in\mathbb C$ with $z\ne0$. Then

$$
\int_0^1f(x)\,e^{zx}\,dx=\sum_{j=0}^{n}(-1)^j\,\frac{f^{(j)}(1)\,e^{z}-f^{(j)}(0)}{z^{j+1}} .
$$

## Depends on

None.

## Proof depends on

- [Evaluating the formal derivative](../../calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md) (Mathlib, `Polynomial.hasDerivAt`), for the derivatives $f^{(j)}$
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Product rule for holomorphic functions](../../calculus-in-normed-spaces/frechet-derivatives/product-rule-holomorphic.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), for $w\mapsto zw$ and for the restriction to the real line $x\mapsto x\in\mathbb C$
- [Integral of a derivative on an ordered interval](integral-of-a-derivative-on-an-ordered-interval.md), with values in $\mathbb C$, for the final integration

## Expansion

The proof checks that an explicit antiderivative has the derivative $f(x)e^{zx}$. No further steps need pages.

## Sources

The formula and its proof are derived here.
