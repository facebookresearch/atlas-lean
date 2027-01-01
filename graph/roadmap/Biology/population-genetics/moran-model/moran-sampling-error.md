# Error from sampling mutants with replacement

Let $1\le n\le N$ and $0\le x\le N$ be integers. Of $N$ labels, mark $x$
as mutants. The probability of drawing only mutants is $H_N(x,n)$ for
a uniform sample of $n$ distinct labels and $(x/N)^n$ for $n$ independent
uniform draws with replacement. Uniformly in $x$,

$$\left|H_N(x,n)-(x/N)^n\right|
\le 1-\frac{(N)_n}{N^n}
\le \frac{\binom n2}{N}.$$

Here $(N)_n=N(N-1)\cdots(N-n+1)$. The middle quantity is the probability
of a repeated label among the independent draws. For $n=1$ it is zero.

## Depends on

- [The all-mutant sampling matrix](moran-sampling-matrix.md)
- [Hypergeometric mass function](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric-real.md)
- [Collision probability for uniform draws](../../../ComputerScience/cryptography/hash-functions/birthday-bound/collision-prob.md)

## Proof depends on

- [Total variation distance](../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Marked items in a uniform random sample](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md)
- [Exact probability of a collision](../../../ComputerScience/cryptography/hash-functions/birthday-bound/collision-prob-eq.md)
- [Birthday upper bound](../../../ComputerScience/cryptography/hash-functions/birthday-bound/collision-prob-le.md)

## Sources

- L. Dümbgen, R. J. Samworth and J. A. Wellner, [*Bounding distributional errors via density ratios*](https://arxiv.org/abs/1905.03009v6), Bernoulli 27 (2021), 818–852, §1, pp. 1–2 (event probability bound), §2, (3)–(4) and the urn model on p. 4, and proof of Theorem 2, pp. 18–19. The event here is $k=n$ marked draws with $L=x$ marked labels.
