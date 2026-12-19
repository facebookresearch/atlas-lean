# Maurer and Pontil's one-sided empirical Bernstein inequality

Let $n \ge 2$ be an integer and let $Z,Z_1,\ldots,Z_n$ be independent real random variables
on a probability space, all with the same distribution on $[0,1]$. Write

$$
\bar Z_n=\frac{1}{n}\sum_{i=1}^n Z_i,\qquad
V_n=\frac{1}{n(n-1)}\sum_{1\le i<j\le n}(Z_i-Z_j)^2.
$$

For every $0<\delta<1$, with probability at least $1-\delta$ over the sample $Z_1,\ldots,Z_n$,

$$
\mathbb E[Z]-\bar Z_n
\le \sqrt{\frac{2V_n\ln(2/\delta)}{n}}
+\frac{7\ln(2/\delta)}{3(n-1)}.
$$

The source writes $\delta>0$; for $\delta\ge 1$ the probability lower bound is vacuous
where the expression is real.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Sample mean of the first N terms of a sequence](../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/sample-mean.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Bennett's inequality and its Bernstein relaxation](../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/bennett-inequality.md)
- Maurer and Pontil, Theorem 11: the independent, not necessarily identically distributed case, with $\mathbb E[\bar Z_n]$ in place of $\mathbb E[Z]$. Its proof uses Bennett's inequality for the mean with the average of the individual variances and the lower tail estimate for $\sqrt{V_n}$ in Theorem 10, (3).

## Sources

- A. Maurer and M. Pontil, [*Empirical Bernstein Bounds and Sample Variance Penalization*](https://www.cs.mcgill.ca/~colt2009/papers/012.pdf), COLT 2009, Theorem 1 (hypotheses), §1.1, Theorem 4 (bound and normalization), §1.2 and §2, Theorems 10 and 11 (proof).
- A. Maurer and M. Pontil, *Empirical Bernstein Bounds and Sample Variance Penalization*, [arXiv:0907.3740v1](https://arxiv.org/pdf/0907.3740v1), Theorems 1 and 4 and §2, Theorem 11.
