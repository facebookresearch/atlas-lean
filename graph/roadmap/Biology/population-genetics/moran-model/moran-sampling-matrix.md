# The all-mutant sampling matrix

For each positive integer $N$, let $H_N$ be the real matrix with rows
$x\in\{0,\ldots,N\}$ and columns $a\in\{1,\ldots,N\}$ given by

$$H_N(x,a)=\frac{\binom{x}{a}}{\binom{N}{a}}.$$

The denominator is positive and $\binom{x}{a}=0$ when $a>x$. The entry
is the hypergeometric mass at $a$ for $a$ draws from $N$ individuals with
$x$ mutants: the probability that a uniformly chosen set of $a$ distinct
individuals consists entirely of mutants.

## Depends on

- [Hypergeometric mass function](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric-real.md)
- [Hypergeometric distribution](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric.md)

## Proof depends on

- [Marked items in a uniform random sample](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md)
- [Binomial formula for the hypergeometric mass](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-real-of-le.md)

## Sources

- S. Jansen and N. Kurt, [*On the notion(s) of duality for Markov processes*](https://arxiv.org/abs/1210.7193v2), Probability Surveys 11 (2014), 59–120, Example 4.7, p. 36 (the set to avoid consists of the $N-x$ nonmutants).
- L. Dümbgen, R. J. Samworth and J. A. Wellner, [*Bounding distributional errors via density ratios*](https://arxiv.org/abs/1905.03009v6), Bernoulli 27 (2021), 818–852, §2, p. 4 and proof of Theorem 2, pp. 18–19 (hypergeometric mass with $L=x$ and $k=n=a$).
