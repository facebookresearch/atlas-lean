# The controlled renorming disk

Let $E\ne0$ be a separable real or complex Banach space with $\lambda$-BAP, $\lambda\ge1$. Use the controlled expansion $(a_j,\phi_j)$ with tolerance $\delta_k$, coefficient space $F_a$, partial sums $S_k\eta$, and synthesis $B:F_a\to E$. Set $C_k=\lambda(1+\delta_k)$ and $W=\{\eta\in F_a:\|B\eta\|\le1,\ \|S_k\eta\|\le C_k\text{ for every }k\}$. This is a bounded convex balanced neighborhood of zero, hence an absorbing disk.

## Construction

Each constraint is a continuous norm inequality: synthesis is bounded, and each partial sum has norm at most the defining supremum. The raw unit ball satisfies every constraint because $\|B\|\le1$ and $C_k\ge1$. Conversely, the partial-sum bounds imply $\|\eta\|_{F_a}\le C_1$. The raw unit ball gives absorption, and continuity gives closedness.

## Depends on

- [The lambda-bounded approximation property](../../lambda-bounded-approximation-property.md)
- [A controlled normalized identity expansion](../approximating-operators/controlled-rank-one-identity-expansion.md)
- [The coefficient series space](../coefficient-spaces/coefficient-series-space.md)
- [Analysis and synthesis operators](../coefficient-spaces/analysis-synthesis-operators.md)
- [The monotone coordinate basis of the coefficient space](../coefficient-spaces/coefficient-unit-basis-monotone.md)
- [The gauge of an absorbing disk](../../../../duality-and-weak-topologies/locally-convex-spaces/theory/foundations/disk-gauge.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Renorming disk W, printed p. 6.
