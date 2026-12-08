# Weak compactness of scalar measures through uniform countable additivity

For \(H\subset\operatorname{ca}_{\mathrm{BV}}(\Sigma;\mathbb R)\), the weak closure of \(H\) is compact if and only if there is \(M<\infty\) with \(\lVert\lambda\rVert_{\mathrm{TV}}\le M\) for all \(\lambda\in H\), and for every measurable \(A_j\downarrow\varnothing\),

$$\sup_{\lambda\in H}|\lambda(A_j)|\longrightarrow0.$$

The supremum of the empty family is interpreted as zero.

## Proof outline

For necessity, a violating decreasing-set sequence has a weakly convergent subsequence by the existing Eberlein–Šmulian theorem. Common scalar control and the isometric RN-density map put it in finite L1; Dunford–Pettis uniform integrability contradicts the violation. For sufficiency, uniform scalar countable additivity gives uniform variation continuity, finite control tests and a single finite positive control for the whole bounded family. RN densities then form a uniformly integrable bounded real L1 family. The existing finite-measure Dunford–Pettis theorem gives weakly compact closure, and the continuous indefinite-integral map carries it to a weakly compact set containing the original family. No countably generated hypothesis on the measurable space is introduced.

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
- [Uniform scalar countable additivity controls variations](../scalar-compactness-proof/uniform-countable-additivity-variation.md)
- [Uniform variation countable additivity yields uniform scalar absolute continuity](../scalar-compactness-proof/uniform-ac-from-variation-continuity.md)
- [Uniformly countably additive scalar families admit finite control tests](../scalar-compactness-proof/finite-variation-control-tests.md)
- [A bounded uniformly additive scalar family has a common uniform control](../scalar-compactness-proof/global-scalar-variation-control.md)
- [Scalar Radon–Nikodym densities give the variation-norm isometry](../scalar-compactness-proof/scalar-radon-nikodym-isometry.md)
- [Uniform scalar variation control gives uniformly integrable RN densities](../scalar-compactness-proof/controlled-scalar-densities-uniform-integrability.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem 1.3 and its complete printed proof, pp. 290–292. The proof replaces the printed abbreviated indicator-testing step by an actual RN-density limit.
