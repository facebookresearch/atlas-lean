# Weak compactness passes both ways to the dual adjoint

For real Banach spaces \(X,E\) and a bounded real-linear map \(T:X\to E\), \(T\) is weakly compact if and only if \(T^*:E^*\to X^*\), \(T^*\ell=\ell\circ T\), is weakly compact.

## Proof outline

Apply the second-adjoint criterion. If \(T^{**}(X^{**})\subset J_E(E)\), then \(T^{***}z\) is the canonical image in \(X^{***}\) of \(T^*(z\circ J_E)\). Conversely, weak compactness of \(T^*\) implies that \(T^{***}z\) lies in \(J_{X^*}(X^*)\). For \(z\in E^{***}\) annihilating \(J_E(E)\), evaluation on \(J_X(X)\) shows \(T^{***}z=0\). Thus every \(T^{**}x^{**}\) annihilates that annihilator. Hahn–Banach separation of the norm-closed subspace \(J_E(E)\) puts it in this subspace.

## Depends on

- [Weakly compact bounded linear operators](weakly-compact-operator.md)
- [The canonical bidual map](../../../../banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-map.md)

## Proof depends on

- [Weak compactness through the second adjoint](gantmacher-bidual-range.md)
- [A Banach space has weakly closed canonical bidual range](bidual-range-weakly-closed.md)
- [The continuous dual of a normed space is Banach](../../../../banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/continuous-dual-completeness.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). §3, recalled weakly compact adjoint equivalence, p. 300; explicit bidual/annihilator proof.
