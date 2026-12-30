# Expected number of successful mutation origins

Fix a positive integer $N$ and one generation with $2N$ gene copies. On a
probability space let $B_i$ be the event that copy $i$ acquires a mutation
of the specified class and $A_i\subseteq B_i$ the event that this mutation
arises and eventually fixes. Both events are measurable for each
$i=0,\ldots,2N-1$.

Suppose $\Pr(B_i)=u\in[0,1]$ for every copy. For $u>0$ assume the same
conditional probability $\Pr(A_i\mid B_i)=\pi\in[0,1]$ for every copy,
under the actual joint law of the events. For $u=0$ take any
$\pi\in[0,1]$ without conditioning. No independence is required.

The **origination flux** is the expectation of the number of these births
that succeed, not the number of fixations completed in this generation:

$$J=\mathbb E\!\left[\sum_{i=0}^{2N-1}\mathbf 1_{A_i}\right]=2Nu\pi.$$

In particular $J=0$ if $u=0$, and $J=u$ if $\pi=1/(2N)$, as in the
[neutral copying model](../neutral-substitution-expected-eventual-fixer-ori.md) at constant size.

## Depends on

- [Partial sums of indicators](../../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/partial-sum-indicators.md)

## Proof depends on

- [Expectation of a sum of indicators](../../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/integral-partial-sum-indicators.md)
- [Wright–Fisher fixation probability for the constant-size neutral example](../../population-genetics/wright-fisher-markov-chain/measure-real-exists-eq-last.md)

## Sources

- ATLAS, `MathlibExt.Probability.PairwiseIndepSLLN`, `ProbabilityTheory.partialSumIndicators`, for the counting convention. The conditional fixation identity, including the zero-input case, is derived here.
