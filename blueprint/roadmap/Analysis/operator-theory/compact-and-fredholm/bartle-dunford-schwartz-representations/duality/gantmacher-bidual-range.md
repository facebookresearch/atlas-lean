# Weak compactness through the second adjoint

Let \(X,E\) be real Banach spaces and \(T:X\to E\) bounded real-linear. With \(T^*\ell=\ell\circ T\), one has\n\n$$T\text{ is weakly compact}\quad\Longleftrightarrow\quad T^{**}(X^{**})\subseteq J_E(E).$$

## Proof outline

For the forward implication, approximate each point of the bidual unit ball by a Goldstine net in \(J_X(B_X)\). Weak compactness of the image supplies a subnet limit in \(E\); weak* continuity identifies its image under \(J_E\) with \(T^{**}x^{**}\). For the reverse implication, the bidual ball is weak* compact by Alaoglu. Its image under \(T^{**}\) is weak* compact inside \(J_E(E)\); the weak embedding of \(J_E\) turns this into a weakly compact subset of \(E\) containing \(T(B_X)\). Scale the argument for arbitrary bidual points.

## Depends on

- [Weakly compact bounded linear operators](weakly-compact-operator.md)
- [The canonical bidual map](../../../../banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-map.md)
- [Weak-star topology on the continuous dual](../../../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on

- [Goldstine's theorem](../../../../banach-spaces/duality-and-weak-topologies/goldstine.md)
- [Banach–Alaoglu–Bourbaki theorem](../../../../banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)
- [The bidual map is a weak topological embedding](../../../../banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-weak-embedding.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). §3, recalled second-adjoint criterion, p. 300. The proof is the explicit Goldstine–Alaoglu deduction from the cited established criterion.
