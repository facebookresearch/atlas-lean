# Bounded convergence for finite-semivariation vector integration

Let \(\mu\) be a real Banach-valued vector measure and \(f_n,f\in B_b(S;\mathbb R)\). Suppose \(\sup_n\lVert f_n\rVert_\infty<\infty\) and \(f_n\to f\) outside a measurable set N with \(\operatorname{sv}_\mu(N)=0\). Then for each measurable A,\n\n$$\int_A f_n\,d\mu\longrightarrow\int_A f\,d\mu\quad\text{in norm}. $$

## Proof outline

Choose a faithful finite positive control ν. The exceptional N is ν-null. Apply finite-measure Egorov with an exceptional measure allowance strictly smaller than the control threshold. On its complement uniform convergence makes the integral difference small; on the exceptional set use the uniform bound and small semivariation. The case μ=0 is immediate.

## Depends on

- [Bounded Bartle integration through uniform simple approximation](../bounded-bartle-integration/bounded-bartle-integral.md)
- [Real semivariation of a vector measure](../measure-variation/real-semivariation.md)

## Proof depends on

- [A vector measure has a faithful finite semivariation control](../control-measures/vector-semivariation-control.md)
- [Localized semivariation bound for bounded Bartle integration](../bounded-bartle-integration/bounded-bartle-semivariation-bound.md)
- [Egorov’s theorem for finite measures](../../../integration/egorov-s-theorem/egorov-finite-measure.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem 2.8 and the proof of Corollary 3.3, pp. 298–299, 301; bounded specialization.
