# Jensen's inequality for concave utility on an interval

Let $I\subseteq\mathbb{R}$ be an interval and $u:I\to\mathbb{R}$ be concave. Let $X$ be an integrable real random variable on a probability space, with values in $I$, such that $u(X)$ is integrable. Then $m=E[X]$ lies in $I$ and

$$
E[u(X)]\le u(m).
$$

Thus a decision maker who ranks lotteries by expected utility weakly prefers the sure payoff $m$ to $X$.

For the formulation on the whole real line, see [integral Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md).

## Depends on

- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Sources

- J. R. Norris, [*Probability and Measure*](https://www.statslab.cam.ac.uk/~jrn10/Lectures/pmall.pdf), University of Cambridge lecture notes, §4.3, Lemma 4.3.1 and Theorem 4.3.2 (proof for convex functions; apply it to $-u$).
- L. Horváth and J. Pečarić, [*Refinements of the Classical Jensen's Inequality Coming from Refinements of the Discrete Jensen's Inequality*](https://scik.org/index.php/aia/article/download/2231/1138), *Advances in Inequalities and Applications* 2015:8 (2015), Theorem A, p. 2 (mean membership and the convex form of the inequality).
- M. Yildiz, *Decision Theory*, MIT 14.12 Economic Applications of Game Theory, Fall 2012, Chapter 2, §2.4, pp. 18–19 (expected-utility interpretation for binary gambles).
