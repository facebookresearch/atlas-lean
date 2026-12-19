# Uniform rank of a tie-free exchangeable sample

Let $n\ge 1$ be an integer. Let $(S_1,\ldots,S_n)$ be a random vector of real scores whose joint law is invariant under every permutation of its coordinates. Suppose $\Pr(S_i=S_j)=0$ for each $i\ne j$. For every $i\in\{1,\ldots,n\}$ and every integer $0\le k<n$, the strict rank count of $S_i$ satisfies

$$
\Pr\bigl(\#\{1\le j\le n:S_j<S_i\}=k\bigr)=\frac1n.
$$

## Depends on

- [Exchangeability of a finite vector](../../../../../Probability/random-walks/first-passage-and-arcsine-universality/is-exchangeable.md)
- [Strict rank count](../../../../../Probability/hypothesis-testing/split-conformal-prediction/rank-count.md)

## Proof depends on

- [Rank counts of distinct coordinates form a permutation](../../../../../Probability/hypothesis-testing/split-conformal-prediction/card-filter-rank-count-lt-of-injective.md)
- [Averaging over an invariant finite group](../../../../../Probability/hypothesis-testing/permutation-tests/measure-eq-card-div-of-ae-card-filter-sm.md)

## Sources

- J.-M. Dufour, [*Monte Carlo tests with nuisance parameters*](https://doi.org/10.1016/j.jeconom.2005.06.007), *Journal of Econometrics* 133 (2006), §2.1, Lemma 2.1 and its proof in the appendix. Dufour counts ranks from one.
