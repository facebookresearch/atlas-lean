# Uniform variation countable additivity yields uniform scalar absolute continuity

Let H be a family of finite signed measures, all absolutely continuous to a finite positive \(\nu\). If \(\sup_{\lambda\in H}|\lambda|(A_n)\to0\) for every measurable \(A_n\downarrow\varnothing\), then

$$\nu(A)\to0\quad\Longrightarrow\quad\sup_{\lambda\in H}|\lambda|(A)\to0.$$

## Proof outline

If this fails, choose sets A_n with ν(A_n)≤2^(−n) and selected variations bounded below. The decreasing tail unions have ν-null intersection Z. Remove Z; every signed variation vanishes on Z, so the chosen variations remain bounded below on decreasing sets with empty intersection, a contradiction.

## Depends on

- [The normed space of finite-variation vector measures](../variation-norm-spaces/bounded-variation-measure-space.md)
- [Measure](../../../measures/measures-and-countable-additivity/measures/measure.md)
- [Finite-variation measures absolutely continuous to a fixed measure](../variation-norm-spaces/absolutely-continuous-variation-space.md)

## Proof depends on

- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Continuity of measures from below and from above](../../../measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)
- [Absolute continuity is preserved by total variation](../variation-norm-spaces/absolute-continuity-variation.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem1.4 and its control mechanism, pp292–293; explicit variation-continuity argument.
