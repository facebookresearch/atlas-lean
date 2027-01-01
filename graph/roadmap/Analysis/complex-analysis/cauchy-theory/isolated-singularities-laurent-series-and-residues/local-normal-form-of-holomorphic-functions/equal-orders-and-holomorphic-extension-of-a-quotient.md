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

- [Removing the order difference from a quotient](removing-the-order-difference-from-a-quotient.md)
- [A fixed annulus detects equal orders](a-fixed-annulus-detects-equal-orders.md)
- [Holomorphic functions are continuous](../../cauchy-riemann-equations/holomorphic-implies-continuous.md)

## Expansion

For equal orders take the unit itself as the extension. Conversely, use continuity at $a$ to trap the extension in the annulus with radii $|H(a)|/2$ and $2|H(a)|$ on a smaller disc. Only the punctured agreement is needed there.

## Sources

The forward implication (equal finite orders imply a holomorphic extension of $g/f$ with nonzero value at $a$) is derived here.

For the reverse implication, see Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Analysis/Meromorphic/Order.lean`: `meromorphicOrderAt_mul_of_ne_zero` (lines 993–995) and `meromorphicOrderAt_congr` (lines 284–285).

The meromorphy and order conventions are those of Mathlib at the pinned revision, `MeromorphicAt` in `Mathlib.Analysis.Meromorphic.Basic` and `meromorphicOrderAt` in `Mathlib.Analysis.Meromorphic.Order`.
