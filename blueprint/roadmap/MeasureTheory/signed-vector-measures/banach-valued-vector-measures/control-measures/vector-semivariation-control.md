# A vector measure has a faithful finite semivariation control

For every real Banach-valued norm-countably-additive \(\mu\) on \((S,\Sigma)\), there is a finite positive \(\nu\) such that \(\nu(A)\le\operatorname{sv}_\mu(A)\) for measurable \(A\), and for every \(\varepsilon>0\) some \(\delta>0\) satisfies\n\n$$\nu(A)<\delta\quad\Longrightarrow\quad\operatorname{sv}_\mu(A)<\varepsilon.$$\n\nIn particular, \(\nu(A)=0\) if and only if \(\operatorname{sv}_\mu(A)=0\).

## Proof outline

Apply uniform scalar control to the dual-unit-ball scalarizations. For a real signed measure, variation on A is bounded by twice the supremum of its masses on measurable subsets of A; the same small-set estimate thus controls semivariation. The normalized sum in the scalar-control construction is dominated by the scalarized-variation supremum. The two displayed properties give equality of null sets, including the zero-measure case.

## Depends on

- [Vector-valued countably additive measures](../measure-variation/vector-measure.md)
- [Real semivariation of a vector measure](../measure-variation/real-semivariation.md)
- [Measure](../../../measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Scalarizations of a vector measure are relatively weakly compact](scalarizations-weakly-compact.md)
- [Weakly compact scalar measures admit uniform absolute-continuity control](weakly-compact-scalar-uniform-control.md)
- [The finite bound supplied by real semivariation](../measure-variation/real-semivariation-bound.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Corollary 2.4 and its proof, p. 294; its final control choice is retained.
