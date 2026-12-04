# A countable family of scalar measures has a common finite control

Let \(\lambda_n\in\operatorname{ca}_{\mathrm{BV}}(\Sigma;\mathbb R)\), \(n\ge0\). The positive measure\n\n$$\nu=\sum_{n\ge0}\frac{2^{-n-1}}{1+\lVert\lambda_n\rVert_{\mathrm{TV}}}|\lambda_n|$$\n\nis finite, satisfies \(\nu(S)\le1\), and has \(\nu(A)=0\) exactly when \(|\lambda_n|(A)=0\) for every \(n\), for each measurable \(A\). Each \(\lambda_n\) is absolutely continuous with respect to \(\nu\).

## Proof outline

The total masses are bounded by the summable weights. Every weight is positive, so a zero sum on a measurable set forces every summand to vanish. The individual domination \(|\lambda_n|\le 2^{n+1}(1+\lVert\lambda_n\rVert_{\mathrm{TV}})\nu\) also gives small-set absolute continuity.

## Depends on

- [The normed space of finite-variation vector measures](../variation-norm-spaces/bounded-variation-measure-space.md)
- [Measure](../../../measures/measures-and-countable-additivity/measures/measure.md)
- [Total variation of a Banach-valued measure](../measure-variation/total-variation.md)

## Proof depends on

- [Absolute continuity of positive measures](../density-support/positive-measure-absolute-continuity.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Lemma 1.2 and its proof, p. 290; normalized weights and the displayed mass bound are direct deductions.
