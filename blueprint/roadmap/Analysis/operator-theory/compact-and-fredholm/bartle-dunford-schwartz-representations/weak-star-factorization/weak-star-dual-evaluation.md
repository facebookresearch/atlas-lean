# Weak*-continuous real-linear functionals are vector evaluations

For a real normed space E, each real-linear \(\Phi:E^*\to\mathbb R\) continuous for \(\sigma(E^*,E)\) has a unique \(x\in E\) such that \(\Phi(\ell)=\ell(x)\) for all \(\ell\in E^*\). Completeness of E is not required.

## Proof outline

Use the finite-evaluation neighborhood and kernel lemmas. The finite-coordinate factorization gives Phi(ell)=sum_i a_i ell(x_i)=ell(sum_i a_i x_i). The norm-dual separates points, so this vector is unique.

## Depends on

- [Weak-star topology on the continuous dual](../../../../../Topology/topological-modules/weak-star-topology.md)
- [The canonical bidual map](../../../../banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-map.md)

## Proof depends on

- [A weak*-continuous functional is bounded on a finite-evaluation neighborhood](finite-evaluation-neighborhood.md)
- [Finite evaluation kernels lie in the functional kernel](evaluation-kernel-factor.md)
- [A functional vanishing on a finite-coordinate kernel is a coordinate combination](finite-coordinate-linear-factorization.md)
- [The canonical bidual map preserves norms](../../../../banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-isometry.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem3.1 converse, p300; finite-coordinate proof of its weak*-dual step.
