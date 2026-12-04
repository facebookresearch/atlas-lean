# The range of a vector measure is relatively weakly compact

If \(\mu\) is a norm-countably-additive real Banach-valued vector measure, then \(\{\mu(A):A\in\Sigma\}\) has compact closure in \(\sigma(E,E^*)\).

## Proof outline

The scalarization operator is weakly compact, hence so is its adjoint. Set evaluation \(\phi_A(\lambda)=\lambda(A)\) has norm at most one in the scalar-measure dual, and \(U_\mu^*\phi_A=J_E\mu(A)\). The range therefore has relatively weakly compact image in E**. Its weak closure stays in the weakly closed range J_E(E), and the weak embedding returns it to E. Use the unit ball of evaluation functionals; the empty-set functional is zero.

## Depends on

- [Vector-valued countably additive measures](../measure-variation/vector-measure.md)
- [Weak topology on a normed space](../../../../Analysis/banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/weak-topology.md)
- [The canonical bidual map](../../../../Analysis/banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-map.md)

## Proof depends on

- [Scalarizations of a vector measure are relatively weakly compact](scalarizations-weakly-compact.md)
- [Weak compactness passes both ways to the dual adjoint](../../../../Analysis/operator-theory/compact-and-fredholm/bartle-dunford-schwartz-representations/duality/weak-compactness-dual-adjoint.md)
- [A Banach space has weakly closed canonical bidual range](../../../../Analysis/operator-theory/compact-and-fredholm/bartle-dunford-schwartz-representations/duality/bidual-range-weakly-closed.md)
- [The bidual map is a weak topological embedding](../../../../Analysis/banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-weak-embedding.md)
- [Finite-variation vector measures form a Banach space](../variation-norm-spaces/bounded-variation-completeness.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem 2.9 and its proof, p. 299. The printed “unit sphere” is used only through the valid norm-at-most-one estimate.
