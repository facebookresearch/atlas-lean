# Weighted autocorrelation of a pattern in a Markov text

Let $V$ be an alphabet with decidable equality, possibly infinite. Let $H=h_1\cdots h_m$ be a word over $V$ of length $m\ge 1$, and assign arbitrary real weights $P(a,b)$ to ordered pairs of letters in $V$. Write $B(H)$ for the [autocorrelation set](pattern-occurrence-moments/autocorr-set.md): the lengths $1\le k\le m$ for which the first $k$ letters of $H$ agree with the last $k$ letters in order.

The **weighted autocorrelation polynomial** of $H$ is

$$
A_H(z)=\sum_{k\in B(H)}\left(\prod_{i=k}^{m-1}P(h_i,h_{i+1})\right)z^{m-k}\in\mathbb R[z].
$$

For an overlap of length $k$, the shift is $m-k$. The product starts at the last letter $h_k$ of the matched prefix and weights the successive steps to $h_m$. For the full overlap $k=m$ it is the empty product $1$, including when $m=1$. The definition uses no initial distribution and imposes no stochasticity condition on $P$.

## Remarks

The source's claims beyond the statement above. For the probability interpretation of $a_j=[z^j]A_H(z)$, see the ATLAS [conditional match theorem](../../not-yet-classified/markov-autocorrelation/markov-autocorrelation-coeff-joint-match.md). Its setting is a [stationary first-order Markov chain](pattern-occurrence-moments/is-stationary-chain.md) on a finite alphabet. Here $P$ is a nonnegative transition matrix with row sums $1$, and $\pi$ is a probability vector with $\pi P=\pi$. The [chain weight](pattern-occurrence-moments/markov-prob.md) must satisfy $p=\pi(h_1)\prod_{i=1}^{m-1}P(h_i,h_{i+1})>0$.

The theorem concerns a [match](../../../ComputerScience/string-algorithms/string-matching-problem/match-at.md) at offset $t+j$ given one at $t$, with offsets counted from zero, $0\le j<m$ and $t+j+m\le n$ in a text of length $n$. Distinct starts count as separate [occurrences](pattern-occurrence-moments/occurrences.md), even when the copies overlap. The case $m-j\notin B(H)$ gives $a_j=0$.

For independent letters with common law $q$, take $P(a,b)=q(b)$. The completion weight is the [tail weight](pattern-occurrence-moments/tail-prob.md) of the appended letters. For example, with fair bits $B(00)=\{1,2\}$ and $A_{00}(z)=1+z/2$: the constant term is the full overlap, and the coefficient of $z$ is the weight of appending one more zero.

## Informally uses

- [Correlation-polynomial generating function for pattern avoidance](correlation-polynomial-generating-function-for-pattern-avoidance-and-c.md): the underlying overlap lengths, without the Markov completion weights.

## Sources

- ATLAS, `MathlibExt/Combinatorics/Words/MarkovAutocorrelation.lean`: `markovAutocorrelation` (polynomial, including the full overlap), `coeff_markovAutocorrelation` (coefficient formula) and `markovAutocorrelation_coeff_joint_match` (conditional probability).
- ATLAS, `MathlibExt/Combinatorics/Words/PatternOccurrenceMoments.lean`: `autocorrSet`, `IsStationaryChain`, `markovProb` and `occurrences`; for independent letters, `tailProb` and `sum_bernoulliProb_matchesAt_overlap` (distinct overlapping starts).
- Mathlib v4.36.0, `Mathlib/Algebra/Polynomial/Basic.lean`, `Polynomial.monomial`, and `Mathlib/LinearAlgebra/Matrix/Stochastic.lean`, `Matrix.mem_rowStochastic_iff_sum`.
- Fair bits: ATLAS, `MathlibExtTest/Combinatorics/Words/MarkovAutocorrelation.lean`, `fairChain`, `overlapsFF` (the two overlap lengths) and the example at lines 36–38 (the coefficient of $z$ for `patFF`).
- Background for the Markov case: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), 631–649 ([author copy](https://www.cs.purdue.edu/homes/spa/papers/frequency.ps)), Definitions 1–2 and equation (4) (not read; unverified).
