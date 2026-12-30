# The ultraweak topology from series of operator coefficients

Let $H$ be a complex Hilbert space, not necessarily separable, with inner product linear in the second argument. On the bounded linear operators $B(H)$, the [ultraweak topology defined by trace-class operators](ultraweak-operator-topology.md) is also the weakest topology making all the maps

$$
T\longmapsto \sum_{k\in\mathbb N}\langle\eta_k,T\xi_k\rangle
$$

continuous into $\mathbb C$. Here $\xi$ and $\eta$ range independently over sequences in $H$ with $\sum_k\|\xi_k\|^2<\infty$ and $\sum_k\|\eta_k\|^2<\infty$. Each series converges absolutely. The two topologies therefore give the same subspace topology on every concrete operator algebra, including a corner.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operators and their norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Operator coefficient](../operator-bidual/operator-coefficient.md)
- [Ultraweak topology from the trace pairing](ultraweak-operator-topology.md) and [its restriction to concrete von Neumann algebras](../../representations-and-states/gns-construction/hilbert-cstar-modules-and-weights/ultraweak-topology.md)

## Proof depends on

- [Trace-class operators](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md) and [the basis trace](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)
- [Cauchy–Schwarz](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Represent a vector series by a sum of rank-one operators. In the reverse direction, factor a trace-class operator through the square root of its absolute value and show that only countably many basis vectors contribute.

## Sources

- The equivalence of the two families of functionals is derived here from the basis definition of trace class.
