# Strict Jensen inequality for nonconstant lotteries

Let $I\subseteq\mathbb{R}$ be an interval and $u:I\to\mathbb{R}$ be strictly concave. Let $X$ be an integrable real random variable on a probability space such that $X\in I$ almost surely and $u(X)$ is integrable. As in the weak inequality, $m=E[X]$ lies in $I$; excluded endpoints need not be added to the domain of $u$. Then

$$
E[u(X)]\le u(m),\qquad E[u(X)]=u(m)\ \Longleftrightarrow\ X=m\text{ almost surely}.
$$

In particular, when $X$ is not almost surely constant, a decision maker who ranks lotteries by expected utility strictly prefers the sure payoff $m$ to $X$.

## Proof

If $X=m$ almost surely, then $u(X)=u(m)$ almost surely, which gives equality. This covers singleton intervals and all cases in which the mean is an included endpoint.

Otherwise, the events $X < m$ and $X > m$ both have positive probability: if one had probability zero, the distance from $m$ on the other side would be nonnegative almost surely with expectation zero. Split the probability space into $\{X < m\}$ and its complement. Under the two normalized restrictions, $X$ and $u(X)$ remain integrable, and the conditional means lie in $I$ by weak Jensen. The first conditional mean lies strictly below $m$ and the second strictly above $m$. Applying weak Jensen to each restriction bounds $E[u(X)]$ by the weighted average of the utilities of those means. Strict concavity makes that average strictly smaller than the utility at their weighted mean $m$.

## Depends on

- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Jensen's inequality for concave utility on an interval](jensen-for-concave-utility-on-an-interval.md)
- [Zero integral of a nonnegative function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)

## Sources

- J. M. Aldaz, [*A Measure-Theoretic Version of the Dragomir–Jensen Inequality*](https://doi.org/10.1090/S0002-9939-2011-11088-8), *Proceedings of the American Mathematical Society* **140**(7), 2391–2399 (2012), §1, equation (1) and the equality statement immediately after it (apply these to the strictly convex function $-u$).
