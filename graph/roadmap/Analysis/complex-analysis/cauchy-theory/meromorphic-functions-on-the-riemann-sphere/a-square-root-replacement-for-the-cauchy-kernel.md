# A square-root replacement for the Cauchy kernel

Let $K\subset\mathbb C$ be compact with connected complement. Given $a\notin K$ and $\delta>0$, there are $c$ with $|c-a|=\delta/2$ and a function $h$ holomorphic on a neighbourhood of $K$ such that the same $h$ works for all $w$ with $|w-a|\le4\delta$. Namely, put

$$H_w(z)=h(z)+(w-c)h(z)^2.$$

With an absolute constant $C$, for $z\in K$ one has

$$
|H_w(z)|\le C/\delta,\qquad
\left|\frac1{z-w}-H_w(z)\right|\le C\frac{\delta^2}{|z-w|^3}
\quad\text{if } |z-w|\ge12\delta,
$$

where the first bound holds without the distance restriction.

## Depends on

- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compactness is for the usual topology of the complex plane.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): it is the complement of $K$, not $K$ itself, that must be connected.
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): $h$ is complex differentiable on an open neighbourhood of $K$.
- [Cauchy–Green kernel](../cauchy-green-transform-and-the-d-bar-equation/cauchy-green-kernel.md)

## Proof depends on

- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Expansion

Follow a polygonal path from $a$ to a point $b$ at distance $\delta$ in the complement, stopping at the first exit. Construct a square root of $(z-a)(z-b)$ by multiplying roots of successive ratios along its segments. Normalize its sign at infinity.

## Sources

Derived here. For the approximation theorem see Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5, Appendix B, Theorem B.31, p. 213 (statement only).
