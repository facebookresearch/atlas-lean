# Uniqueness from a one-sided Laplace transform on a real ray

Let $f,g:[0,\infty)\to\mathbb R$ be piecewise continuous and of exponential order. Suppose that, for some $C\in\mathbb R$ and every real $s>C$, the two integrals converge and satisfy

$$\int_0^\infty e^{-st} f(t)\,dt=\int_0^\infty e^{-st}g(t)\,dt.$$

Then $f(t)=g(t)$ at every $t\ge0$ where both functions are continuous, with continuity at $0$ understood from the right. In particular, if both are continuous on the half-line, the transforms determine their values at **every** $t\ge0$. The piecewise-continuous case does not determine the value assigned at a jump.

## Depends on

- [Exponential order at positive infinity](exponential-order-at-positive-infinity.md)
- [Piecewise Continuous On Nonneg](../../../control-theory/optimal-robust-and-adaptive-control/adaptive-control/piecewise-continuous-on-nonneg.md): on compact time intervals the possible discontinuities are finite and the one-sided limits are finite.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): continuity is relative to the nonnegative time domain.
- [Laplace transform with a given value](../laplace-transform/has-laplace.md): equality concerns the values of convergent transforms, not values assigned to divergent integrals.

## Expansion

Supply a proof of the one-sided injectivity result asserted in Lebl’s Theorem 6.1.3 and its extension to common continuity points in the paragraph following the theorem.

## Related topics

- [Uniqueness of the Laplace transform](eq-of-laplace-eq-of-bounded-on-strips.md): a bilateral uniqueness result from a common entire function on opposite half-planes.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../laplace-transform/laplace-transforms-at-the-nonnegative-integers/laplace-values-at-integers-determine-finite-measures.md): that theorem identifies measures rather than the point values of functions.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §6.1.2, Theorem 6.1.3 and the following paragraph on discontinuities, p. 297; p. 296 for exponential order; §6.1.1, p. 294, for the one-sided transform.
