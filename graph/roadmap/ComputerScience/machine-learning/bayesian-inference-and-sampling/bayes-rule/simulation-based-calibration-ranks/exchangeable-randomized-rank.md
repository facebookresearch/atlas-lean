# Uniform randomized rank of an exchangeable sample

Let $n\ge 1$ be an integer and let $(S_1,\ldots,S_n)$ be an exchangeable real random vector: its law is unchanged by every permutation of the coordinates. Give the scores independent uniform $(0,1)$ keys, independent of the entire score vector. Write $R_i^*$ for the zero-based rank of the pair at coordinate $i$ in lexicographic order, with the score first. For every $1\le i\le n$ and every integer $0\le k<n$,

$$
\Pr(R_i^*=k)=\frac1n.
$$

No restriction is placed on the probability that two scores coincide.

## Depends on

- [Exchangeability of a finite vector](../../../../../Probability/random-walks/first-passage-and-arcsine-universality/is-exchangeable.md)
- [Randomized rank with independent uniform keys](randomized-rank.md)

## Proof depends on

- [Atomless independent identically distributed keys are almost surely distinct](../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/sample-rank-law/ae-injective-pi.md)
- [Uniform rank of a tie-free exchangeable sample](exchangeable-strict-rank.md)

## Sources

- J.-M. Dufour, [*Monte Carlo tests with nuisance parameters*](https://doi.org/10.1016/j.jeconom.2005.06.007), *Journal of Econometrics* 133 (2006), §2.2, Lemma 2.3 and its proof in the appendix, using Lemma 2.1. Dufour counts ranks from one.
