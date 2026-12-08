# Jensen's inequality for concave utility on an interval

Let $I\subseteq\mathbb{R}$ be an interval, with no restriction on whether it is bounded or whether it includes its endpoints, and let $u:I\to\mathbb{R}$ be concave. Let $X$ be an integrable real random variable on a probability space such that $X\in I$ almost surely and $u(X)$ is integrable. Values of $X$ outside $I$ on a null set may be replaced by any point in $I$. Then $m=E[X]$ lies in $I$ and

$$
E[u(X)]\le u(m).
$$

Thus a decision maker who ranks lotteries by expected utility weakly prefers the sure payoff $m$ to $X$. The comparison does not require $u$ to be increasing.

## Proof

Every finite lower or upper bound of $I$ is a bound on $m$ on the same side. If $m$ equals such a bound, the nonnegative distance of $X$ from it has expectation zero, so $X=m$ almost surely. In particular, $m$ cannot equal an excluded endpoint. This proves $m\in I$ and also gives equality when the mean is an included endpoint, including when $I$ is a singleton.

If $m$ is interior to $I$, the supporting-line argument for [integral Jensen's inequality on the whole real line](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md) works with the secants taken only in $I$. By concavity every right secant slope at $m$ is at most every left secant slope there. A finite slope $a$ between the two families therefore gives $u(x)\le u(m)+a(x-m)$ for all $x\in I$, including its included endpoints. Taking expectations proves the inequality. This does not require an extension of $u$ or continuity at either endpoint.

## Depends on

- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Zero integral of a nonnegative function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Additivity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Integral of a constant](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Sources

- L. Horváth and J. Pečarić, [*Refinements of the Classical Jensen's Inequality Coming from Refinements of the Discrete Jensen's Inequality*](https://scik.org/index.php/aia/article/download/2231/1138), *Advances in Inequalities and Applications* 2015:8 (2015), Theorem A, p. 2 (apply it to the convex function $-u$).
- M. Yildiz, [*Decision Theory*](https://ocw.mit.edu/courses/14-12-economic-applications-of-game-theory-fall-2012/dc2132d365c6f2ab8b35f9b5976574f6_MIT14_12F12_chapter2.pdf), MIT 14.12 Economic Applications of Game Theory, Fall 2012, Chapter 2, §2.4, pp. 18–19 (the expected-utility interpretation for binary gambles).
