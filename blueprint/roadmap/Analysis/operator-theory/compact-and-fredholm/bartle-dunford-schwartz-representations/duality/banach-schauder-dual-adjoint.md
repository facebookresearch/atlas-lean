# Schauder’s theorem for Banach dual adjoints

Let \(X,E\) be real Banach spaces and \(T:X\to E\) bounded real-linear. Then \(T\) is compact if and only if its norm-dual adjoint \(T^*:E^*\to X^*\) is compact.

## Proof outline

For compact \(T\), restrict the dual unit ball of \(E\) to the norm-compact closure of \(T(B_X)\). These scalar functions are uniformly bounded and 1-Lipschitz. A finite net in the compact image and a finite net of the bounded real evaluation vectors give a finite uniform net of restrictions. Their pullbacks are norm totally bounded in X*, hence have compact closure because X* is complete. Thus T* is compact. If \(T^*\) is compact, repeat the argument to get compactness of \(T^{**}\) and use \(J_E T=T^{**}J_X\) and the norm-closed isometric range of \(J_E\).

## Depends on

- [Compact operator predicate](../../compactness-foundations/is-compact-operator.md)
- [The canonical bidual map](../../../../banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-map.md)

## Proof depends on

- [Compactness through a positive closed-ball image](../../compactness-foundations/compact-operator-closed-ball.md)
- [The canonical bidual map preserves norms](../../../../banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-isometry.md)
- [The continuous dual of a normed space is Banach](../../../../banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/continuous-dual-completeness.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). §3, recalled compact-adjoint equivalence, p. 300.
- H. Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Springer, 2011. [Source edition](https://doi.org/10.1007/978-0-387-70914-7_6). Theorem 6.4 and its proof, p. 159. The adjoint is the Banach norm-dual map.
