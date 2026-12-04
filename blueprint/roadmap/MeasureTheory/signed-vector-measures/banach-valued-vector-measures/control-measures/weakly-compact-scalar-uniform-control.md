# Weakly compact scalar measures admit uniform absolute-continuity control

If \(H\subset\operatorname{ca}_{\mathrm{BV}}(\Sigma;\mathbb R)\) is relatively weakly compact, there is a finite positive measure \(\nu\) such that for every \(\varepsilon>0\) there is \(\delta>0\) with\n\n$$\nu(A)<\delta\quad\Longrightarrow\quad\sup_{\lambda\in H}|\lambda(A)|<\varepsilon$$\n\nfor measurable \(A\). One can choose \(\nu(A)\le\sup_{\lambda\in H}|\lambda|(A)\); if \(H\) is empty, choose \(\nu=0\).

## Proof outline

Use the finite-control contradiction in Theorem 1.4: failure gives measures and exceptional sets with very small variation for earlier measures but a fixed later mass. A weakly convergent subsequence, common control and finite-measure L1 uniform integrability contradict this pattern. Choose finite control families for errors \(2^{-n}\), and sum their variation measures with positive weights whose total is at most one. This gives the final domination and uniform control.

## Depends on

- [The normed space of finite-variation vector measures](../variation-norm-spaces/bounded-variation-measure-space.md)
- [Weak topology on a normed space](../../../../Analysis/banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/weak-topology.md)
- [Measure](../../../measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Weak compactness of scalar measures through uniform countable additivity](scalar-measure-weak-compactness.md)
- [A countable family of scalar measures has a common finite control](countable-scalar-control.md)
- [Dunford–Pettis weak compactness criterion](../../../../Analysis/banach-spaces/duality-and-weak-topologies/dunford-pettis-compactness.md)
- [Radon–Nikodym theorem for finite signed measures](../../absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md)
- [The Radon–Nikodym derivative of a finite signed measure is integrable](../../absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/integrable-rn-deriv.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem 1.4, Corollary 1.5 and their proofs, pp. 292–293.
