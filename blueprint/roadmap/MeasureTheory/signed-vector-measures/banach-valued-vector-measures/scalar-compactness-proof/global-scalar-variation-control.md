# A bounded uniformly additive scalar family has a common uniform control

If H is bounded in total variation and uniformly countably additive, there is a finite positive \(\nu\) with

$$\nu(A)\le\sup_{\lambda\in H}|\lambda|(A),\qquad \nu(A)\to0\Rightarrow\sup_{\lambda\in H}|\lambda|(A)\to0.$$

No countability assumption on H or on the measurable space is required.

## Proof outline

For errors2^(−n), choose the finite control lists. Sum their variation measures with positive weights2^(−n)/(p_n(1+M)), where M bounds all variations. The total weight is at most1, giving the domination. A sufficiently small value of ν(A) forces all tests in a selected finite list to be small, hence controls every measure in H. If H is empty or all its measures are zero, take ν=0.

## Depends on

- [The normed space of finite-variation vector measures](../variation-norm-spaces/bounded-variation-measure-space.md)
- [Measure](../../../measures/measures-and-countable-additivity/measures/measure.md)
- [Total variation of a Banach-valued measure](../measure-variation/total-variation.md)

## Proof depends on

- [Uniformly countably additive scalar families admit finite control tests](finite-variation-control-tests.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem1.4 and Corollary1.5, pp292–293; constructive control from uniform countable additivity.
