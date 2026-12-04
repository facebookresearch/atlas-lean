# General bounded operators have a canonical weak* representing set function

For a compact metric K, real Banach E and bounded real-linear \(T:C(K;\mathbb R)\to E\), there is a unique regular weak* representing set function m_T satisfying\n\n$$m_T(A)=T^{**}\Phi_A,\qquad \ell(Tf)=\int_K f\,d\lambda_\ell\quad(f\in C(K;\mathbb R)).$$\n\nIts dual semivariation equals \(\lVert T\rVert\).

## Proof outline

Use Borel-set evaluation and the second adjoint. The scalar measure is the Riesz inverse of T*ell; this proves regularity, integral representation and uniqueness. For weak* continuity, test by f: the evaluation equals ell(Tf). The exact signed-Riesz variation norm gives the semivariation supremum, using the usual dual characterization of the norm of Tf.

## Depends on

- [Regular weak* representing set functions](weak-star-representing-set-function.md)
- [Borel-set evaluation in the bidual of continuous functions](borel-set-bidual-evaluation.md)

## Proof depends on

- [Real-linear Riesz equivalence of regular signed measures](../../../../../MeasureTheory/integration/compact-riesz-representations/signed-integral-equiv.md)
- [Exact variation norm of signed integration](../../../../../MeasureTheory/integration/compact-riesz-representations/norm-signed-integral-dual-eq-total-varia.md)
- [The canonical bidual map preserves norms](../../../../banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-isometry.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem 3.1(a)–(d) and construction, p. 300. The omitted printed details are the explicit Riesz/adjoint deduction given here.
