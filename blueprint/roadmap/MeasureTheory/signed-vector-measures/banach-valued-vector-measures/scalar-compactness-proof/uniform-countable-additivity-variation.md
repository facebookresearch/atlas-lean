# Uniform scalar countable additivity controls variations

Let \(H\subset\operatorname{ca}_{BV}(\Sigma;\mathbb R)\). If for every measurable \(A_n\downarrow\varnothing\), \(\sup_{\lambda\in H}|\lambda(A_n)|\to0\), then also \(\sup_{\lambda\in H}|\lambda|(A_n)\to0\).

## Proof outline

If variation fails to vanish, select a measure and a measurable subset with a fixed scalar mass. Recursively choose later indices so the selected measure has small variation on the next tail. Remove that tail to form disjoint blocks. Their decreasing tail unions still have empty intersection, and their selected scalar masses stay away from zero because later blocks lie in the small-variation tail. This contradicts uniform scalar countable additivity.

## Depends on

- [The normed space of finite-variation vector measures](../variation-norm-spaces/bounded-variation-measure-space.md)
- [Total variation of a Banach-valued measure](../measure-variation/total-variation.md)

## Proof depends on

- [A subset almost realizes real signed variation](real-variation-subset-bound.md)
- [Continuity of measures from below and from above](../../../measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem1.3, pp290–292, with the real variation-subset bound and explicit gliding-block deduction.
