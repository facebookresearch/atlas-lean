# Inverse one-sided Laplace transform on continuous functions

Suppose a real function $F$ is the one-sided Laplace transform of a continuous real function $f$ of exponential order on $[0,\infty)$: for all sufficiently large real $s$, the following integral converges and has value $F(s)$:

$$F(s)=\int_0^\infty e^{-st}f(t)\,dt.$$

On this range of transforms, the inverse Laplace transform $\mathcal L^{-1}F$ denotes the continuous function $f$. This definition presupposes a preimage in the stated class; it is not a formula assigning an inverse to an arbitrary $F$.

## Depends on

- [Laplace transform with a given value](../laplace-transform/has-laplace.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Exponential order at positive infinity](exponential-order-at-positive-infinity.md)

## Proof depends on

- [Uniqueness from a one-sided Laplace transform on a real ray](uniqueness-on-a-real-laplace-ray.md): this is why the choice of continuous preimage in the definition is unambiguous.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §6.1.3, p. 297, definition of the inverse transform immediately before Example 6.1.5; §6.1.2, Theorem 6.1.3 on the same page, for the continuous uniqueness class.
