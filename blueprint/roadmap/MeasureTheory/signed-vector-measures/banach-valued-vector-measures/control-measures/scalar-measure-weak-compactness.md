# Weak compactness of scalar measures through uniform countable additivity

For \(H\subset\operatorname{ca}_{\mathrm{BV}}(\Sigma;\mathbb R)\), the weak closure of \(H\) is compact if and only if there is \(M<\infty\) with \(\lVert\lambda\rVert_{\mathrm{TV}}\le M\) for all \(\lambda\in H\), and for every measurable \(A_j\downarrow\varnothing\),\n\n$$\sup_{\lambda\in H}|\lambda(A_j)|\longrightarrow0.$$\n\nThe supremum of the empty family is interpreted as zero.

## Proof outline

For necessity, choose a hypothetical violating sequence, extract a weakly convergent subsequence by Eberlein–Šmulian, and use a common scalar control. Signed Radon–Nikodym densities form a closed isometric L1 subspace; the existing finite-measure Dunford–Pettis theorem makes them uniformly integrable, contradicting the decreasing-set violation. For sufficiency, take a common control for an arbitrary sequence, restrict its densities to their countably generated σ-algebra, extract setwise convergence on the countable generating algebra and extend it by a monotone-class argument. The setwise-limit lemma supplies a genuine countably additive absolutely continuous limit. Its RN density and L1-dual testing produce a weak limit; then apply Eberlein–Šmulian.

## Depends on

- [The normed space of finite-variation vector measures](../variation-norm-spaces/bounded-variation-measure-space.md)
- [Weak topology on a normed space](../../../../Analysis/banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/weak-topology.md)

## Proof depends on

- [A countable family of scalar measures has a common finite control](countable-scalar-control.md)
- [Uniform countable additivity preserves scalar setwise limits](uniform-countable-additivity-setwise-limit.md)
- [Eberlein–Šmulian theorem](../../../../Analysis/banach-spaces/duality-and-weak-topologies/eberlein-smulian.md)
- [Dunford–Pettis weak compactness criterion](../../../../Analysis/banach-spaces/duality-and-weak-topologies/dunford-pettis-compactness.md)
- [Radon–Nikodym theorem for finite signed measures](../../absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md)
- [The Radon–Nikodym derivative of a finite signed measure is integrable](../../absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/integrable-rn-deriv.md)
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../../../lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md)
- [Finite-variation vector measures form a Banach space](../variation-norm-spaces/bounded-variation-completeness.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../../Analysis/operator-theory/bounded-operators/uniform-boundedness-principle/uniform-boundedness-principle.md)

## Expansion

Decompose the countably generated sub-σ-algebra reduction, diagonal extraction and monotone-class convergence argument. Supply the L1 inclusion and inverse-Radon–Nikodym norm comparisons. Convergence on indicators must be promoted to a genuine L1 weak limit.

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem 1.3 and its complete printed proof, pp. 290–292. The proof replaces the printed abbreviated indicator-testing step by an actual RN-density limit.
