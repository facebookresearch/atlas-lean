# Polynomials can converge pointwise to the indicator of the real axis

There are polynomials $P_n$ in one complex variable such that $P_n(z)\to1$ for each real $z$ and $P_n(z)\to0$ for each $z\in\mathbb C\setminus\mathbb R$. This convergence is pointwise on the plane, not uniform on all compact subsets.

## Depends on

- [Real axis](../../removable-lines-for-holomorphic-functions/real-axis.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Polynomial approximation on a compact set with connected complement](../rational-approximation-with-prescribed-poles/polynomial-approximation-with-connected-complement.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): the real segment and the two closed caps in $|z|\le n$, $|\operatorname{Im}z|\ge1/n$, form a compact union with pairwise disjoint neighborhoods.
- [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md): a compact-uniform limit of these polynomials would be continuous, but the prescribed pointwise limit is discontinuous on the real axis.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §9.2, Example 9.2.4, assertion on p. 212, construction and observation on pointwise convergence on p. 213.
