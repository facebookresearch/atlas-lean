# Compact operators exactly through compact vector-measure range

For compact metric K, real Banach E and a regular-scalarized norm-countably-additive Borel μ, put \(T_\mu f=\int_K f\,d\mu\). Then T_μ is compact if and only if\n\n$$\overline{\{\mu(A):A\in\mathcal B(K)\}}^{\lVert\cdot\rVert}$$\n\nis compact in E.

## Proof outline

If T_μ is compact, Banach Schauder twice makes T_μ** compact. The evaluation functionals Φ_A have norm at most one, and J_E μ(A)=T_μ**Φ_A; use the closed isometric range of J_E. Conversely, let M=sv_μ(K). If M=0, μ=T_μ=0. Otherwise, for a continuous unit-ball integrand clip uniform real simple approximants to [-1,1], then round their coefficients in [-1,1] to a finite ε/(2M)-net and group equal rounded coefficients. The resulting sums belong to a compact finite sum of copies of the compact measure range, and the integral estimate bounds the rounding error. Uniform simple approximation then makes T_μ(B_C(K)) totally bounded. Completeness gives compact closure.

## Depends on

- [Bounded Bartle integration through uniform simple approximation](../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/bounded-bartle-integration/bounded-bartle-integral.md)
- [Compact operator predicate](../../compactness-foundations/is-compact-operator.md)
- [Real-valued signed measure with regular total variation](../../../../../MeasureTheory/signed-vector-measures/regular-signed-measure-subspace-and-continuous-i/regular-signed-measure.md)

## Proof depends on

- [Schauder’s theorem for Banach dual adjoints](../duality/banach-schauder-dual-adjoint.md)
- [Borel-set evaluation in the bidual of continuous functions](../general-representation/borel-set-bidual-evaluation.md)
- [The adjoint of vector integration is signed scalar integration](../weakly-compact-representation/bds-adjoint-scalarization.md)
- [The unique bounded real-linear extension of simple integration](../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/bounded-bartle-integration/bounded-bartle-extension.md)
- [Localized semivariation bound for bounded Bartle integration](../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/bounded-bartle-integration/bounded-bartle-semivariation-bound.md)
- [The represented operator norm is the vector semivariation](../weakly-compact-representation/bds-operator-semivariation-norm.md)
- [The canonical bidual map preserves norms](../../../../banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-isometry.md)
- [Compactness through a positive closed-ball image](../../compactness-foundations/compact-operator-closed-ball.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem 3.8 and its proof, pp. 302–303. The zero-semivariation branch precedes the printed division by 2M.
