# Weighted autocorrelation of a pattern in a Markov text

Let $H=h_1\cdots h_m$ be a nonempty word of positive probability $p$ in a stationary first-order Markov text on a finite alphabet. Write $P$ for the transition matrix and $\pi$ for its stationary distribution, so $p=\pi_{h_1}\prod_{i=1}^{m-1}P_{h_i,h_{i+1}}$. An occurrence is a match at a starting offset; two starts are counted separately even when they overlap.

For $0\le j<m$, write $a_j$ for the conditional probability that a second copy ends $j$ positions after the end of a given copy. The two copies agree on the overlap exactly when the prefix and suffix of length $k=m-j$ of $H$ agree. If they do, then the completion has probability $\prod_{i=k}^{m-1}P_{h_i,h_{i+1}}$; otherwise $a_j=0$. In particular $a_0=1$. Define the weighted autocorrelation polynomial by $A_H(z)=\sum_{j=0}^{m-1} a_j z^j$. In an independent-letter text each completion weight is instead the product of the marginal probabilities of its appended letters. For example, in a fair binary text $H=00$ gives $A_H(z)=1+z/2$.

## Depends on

- [Finite-state Markov chain with a given transition matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Number of pattern occurrences](pattern-occurrence-moments/occurrences.md)
- [Pattern match at an offset](../../../ComputerScience/string-algorithms/string-matching-problem/match-at.md)
- [Chain weight of a word](pattern-occurrence-moments/markov-prob.md)

## Informally uses

- [Correlation-polynomial generating function for pattern avoidance](correlation-polynomial-generating-function-for-pattern-avoidance-and-c.md): the underlying overlap lengths, without the Markov completion weights.

## Sources

- M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian Sequence*, Algorithmica 22 (1998), 631–649, Definitions 1–2 and equation (4), <https://doi.org/10.1007/PL00009244> ([author copy](https://www.cs.purdue.edu/homes/spa/papers/frequency.ps)).
