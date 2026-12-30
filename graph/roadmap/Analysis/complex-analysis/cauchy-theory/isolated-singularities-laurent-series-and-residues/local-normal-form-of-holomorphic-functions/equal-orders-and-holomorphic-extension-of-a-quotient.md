# Equal meromorphic orders and holomorphic extension of a quotient

Let $a\in\mathbb C$ and let $f,g:\mathbb C\to\mathbb C$ be meromorphic at $a$.
Assume that both meromorphic orders at $a$ are finite. The order is a signed integer: positive for a zero of the germ, negative for a pole and zero for a regular nonvanishing germ.
The values assigned to $f$ and $g$ at $a$ do not enter these orders.

Then $\operatorname{ord}_a f=\operatorname{ord}_a g$ if and only if there are a radius $r>0$ and a complex-valued function $H$ holomorphic on the disc $|z-a|<r$ such that $H(a)\ne 0$ and

$$
f(z)\ne 0\quad\text{and}\quad H(z)=\frac{g(z)}{f(z)}\qquad (0<|z-a|<r).
$$

## Depends on

- [Clearing a pole by a finite power](../meromorphy-at-a-point/clearing-a-pole-by-a-finite-power.md)
- [Order of a meromorphic function at a point](../isolated-singularities/meromorphic-order-at.md)
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Order of a meromorphic function as a local factorisation](meromorphic-order-eq-int-iff.md)
- [A function analytic at each point of a set is differentiable on it](../../../../calculus-in-normed-spaces/smooth-maps/analytic-on-nhd-differentiable-on.md)
- [Holomorphic functions are continuous](../../cauchy-riemann-equations/holomorphic-implies-continuous.md)
- [Complex derivative at a point](../../cauchy-riemann-equations/complex-derivative.md)
- [Product rule for holomorphic functions](../../../../calculus-in-normed-spaces/frechet-derivatives/product-rule-holomorphic.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Expansion

- Existence of a holomorphic extension with nonzero central value for equal finite orders.
- Equality of the orders whenever such an extension exists.

## Sources

The forward implication (equal finite orders imply a holomorphic extension of $g/f$ with nonzero value at $a$) is derived here.

For the reverse implication, see Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Analysis/Meromorphic/Order.lean`: `meromorphicOrderAt_mul_of_ne_zero` (lines 993–995) and `meromorphicOrderAt_congr` (lines 284–285).

The meromorphy and order conventions are those of Mathlib at the pinned revision, `MeromorphicAt` in `Mathlib.Analysis.Meromorphic.Basic` and `meromorphicOrderAt` in `Mathlib.Analysis.Meromorphic.Order`.
