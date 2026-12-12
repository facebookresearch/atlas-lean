# Strict Jensen inequality for nonconstant lotteries

Let $I\subseteq\mathbb{R}$ be an interval and $u:I\to\mathbb{R}$ be strictly concave. Let $X$ be an integrable real random variable on a probability space, with values in $I$, such that $u(X)$ is integrable. Then $m=E[X]$ lies in $I$ and

$$
E[u(X)]\le u(m),\qquad E[u(X)]=u(m)\ \Longleftrightarrow\ X=m\text{ almost surely}.
$$

In particular, the inequality is strict if $X$ is not almost surely constant.

## Depends on

- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Jensen's inequality for concave utility on an interval](jensen-for-concave-utility-on-an-interval.md)

## Sources

- M. Schweizer and B. Kotlov, [*Mathematical Finance: Exercise Sheet 8*](https://metaphor.ethz.ch/x/2023/hs/401-4889-00L/ex/MF_Sheet_8_Solutions.pdf), ETH Zürich, Fall 2023, Solution 8.1(a), p. 1 (proof of the strict inequality for a nonconstant lottery; apply it to $-u$).
- J. M. Aldaz, [*A Measure-Theoretic Version of the Dragomir–Jensen Inequality*](https://doi.org/10.1090/S0002-9939-2011-11088-8), *Proceedings of the American Mathematical Society* **140**(7), 2391–2399 (2012), §1, equation (1) and the equality statement immediately after it (apply these to $-u$).
