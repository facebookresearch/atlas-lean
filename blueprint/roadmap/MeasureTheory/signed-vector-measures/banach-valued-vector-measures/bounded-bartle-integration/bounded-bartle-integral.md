# Bounded Bartle integration through uniform simple approximation

Let E be a real Banach space, \(\mu:\Sigma\to E\) a norm-countably-additive vector measure and \(f\in B_b(S;\mathbb R)\). Define\n\n$$I_\mu(f)=\lim_n I_\mu(s_n;S)$$\n\nfor any measurable finite-range \(s_n\to f\) uniformly. The value is independent of this approximating sequence. Write \(\int_A f\,d\mu=I_\mu(f1_A)\) for measurable A.

## Construction

Uniform real simple approximation exists. The semivariation estimate makes the simple integrals Cauchy in E, hence convergent. Applying the estimate to differences of any two approximating sequences gives the same limit. This construction uses finite semivariation and completeness of E.

## Depends on

- [Pointwise bounded real measurable functions](bounded-real-measurable-functions.md)
- [Canonical finite-range integration against a vector measure](simple-bartle-integral.md)
- [Vector-valued countably additive measures](../measure-variation/vector-measure.md)

## Proof depends on

- [Semivariation bounds simple vector integration](simple-bartle-semivariation-bound.md)
- [Every norm-countably-additive vector measure has finite real semivariation](../measure-variation/semivariation-finite.md)
- [Uniform measurable simple-function approximation](../../../measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/exists-simple-func-norm-sub-lt.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Definition 2.5 and Theorem 2.6(a),(c), pp. 295–296, restricted to globally bounded measurable integrands.
