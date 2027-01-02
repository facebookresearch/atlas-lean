# Left-endpoint sums for the Lebesgue–Stieltjes integral

Let $0<u\le\infty$ and let $A,H:[0,u)\to\mathbb R$. Suppose $H$ is continuous and $A$ is right-continuous and of bounded variation on every compact subinterval. For $0\le t<u$, write $dA$ on $(0,t]$ for the finite signed Borel measure assigning $A(b)-A(a)$ to each $(a,b]$ with $0\le a\le b\le t$.

For each $n$ take a partition $\pi_n$ of $[0,\infty)$ given by a strictly increasing sequence starting at zero and tending to infinity. Suppose the supremum of the gaps between consecutive points tends to zero as $n\to\infty$. With $s'$ the successor of $s$ in $\pi_n$, for every $0\le t<u$ one has

$$
\lim_{n\to\infty}\sum_{s\in\pi_n,\ s<t}H(s)\bigl(A(s'\wedge t)-A(s)\bigr)
=\int_{(0,t]} H(r)\,dA(r).
$$

At $t=0$ the sum is empty and the integral is zero.

## Depends on

- [Function of bounded variation on a set](../../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [The Borel measure induced by a monotone right-continuous function](../../../../../MeasureTheory/measures/regular-measures/the-measure-associated-to-a-stieltjes-function/the-borel-measure-induced-by-a-monotone-right-co.md)
- [Net of left-endpoint partition sums](left-partition-sum.md): the sum on the partition cut off at $t$.

## Proof depends on

- [Jordan decomposition of a finite signed measure](../../../../../MeasureTheory/signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md)
- [Dominated convergence](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- A. Eberle, [*Introduction to Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/IntroStoAn1819/IntroStochAnalysis201819.pdf#page=121), University of Bonn lecture notes, 15 April 2019, §5.1, p. 96 (partitions), and §6.1, pp. 116–118, (6.8), Definition 6.1 and the following Remark (ii) (signed measure, integral and convergence of left-endpoint sums).
