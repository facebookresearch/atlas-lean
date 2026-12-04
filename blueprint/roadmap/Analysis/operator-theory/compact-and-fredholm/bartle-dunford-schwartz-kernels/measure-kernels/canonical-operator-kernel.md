# The canonical scalar kernel of a bounded C(K) operator

Let \(T:C(K;\mathbb R)\to C(Q;\mathbb R)\) be bounded real-linear. Its kernel is \(\lambda_q=\operatorname{Riesz}^{-1}(T^*\delta_q)\), where \(\delta_q(g)=g(q)\). It is weak* continuous and \(Tf(q)=\int_K f\,d\lambda_q\).

## Proof outline

Point evaluation is a bounded dual functional. Apply the signed Riesz inverse to its pullback under T. Testing against f gives Tf(q), which is continuous on Q.

## Depends on

- [Regular scalar measure kernels](regular-scalar-measure-kernel.md)
- [Real-linear Riesz equivalence of regular signed measures](../../../../../MeasureTheory/integration/compact-riesz-representations/signed-integral-equiv.md)

## Proof depends on

- [Value of the regular signed integral functional](../../../../../MeasureTheory/signed-vector-measures/regular-signed-measure-subspace-and-continuous-i/signed-integral-dual-apply.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem4.1 and its canonical scalar representation, p303.
