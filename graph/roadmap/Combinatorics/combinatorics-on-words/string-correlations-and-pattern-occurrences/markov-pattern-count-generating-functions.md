# Generating functions for overlapping Markov pattern counts

Let the text follow a [stationary first-order Markov chain](pattern-occurrence-moments/is-stationary-chain.md) on a finite alphabet with primitive transition matrix $P$ and stationary law $\pi$. Let $H=h_1\cdots h_m$ be a word of length $m\ge 1$ with [chain weight](pattern-occurrence-moments/markov-prob.md) $p=\Pr(H)>0$ and [weighted autocorrelation polynomial](weighted-markov-pattern-autocorrelation.md) $A_H(z)$. Let $O_n$ count occurrences in the first $n$ letters; $O_n=0$ for $n<m$. Let $\Pi$ have each row equal to $\pi$ and set $Q=P-\Pi$. With empty products interpreted as $1$, define

$$
F_H(z)=\frac{[Q(I-zQ)^{-1}]_{h_m,h_1}}{\pi_{h_1}},\qquad
D_H(z)=(1-z)A_H(z)+z^m p\bigl(1+(1-z)F_H(z)\bigr).
$$

As formal power series in $z$, the generating functions of the first occurrence end time, the next gap conditional on an occurrence, and the survival probabilities of that gap are, respectively,

$$R(z)=\frac{z^m p}{D_H(z)},\quad M_H(z)=1+\frac{z-1}{D_H(z)},\quad U_H(z)=\frac{1}{D_H(z)}.$$

For a fixed $r\ge1$, $T^{(r)}(z)=\sum_{n\ge0}\Pr(O_n=r)z^n=R(z)M_H(z)^{r-1}U_H(z)$. The bivariate series restricted to positive counts is $\sum_{r\ge1}u^r T^{(r)}(z)=R(z)U_H(z)u/(1-uM_H(z))$. To include zero counts, add $T^{(0)}(z)=(1-R(z))/(1-z)$, the first-occurrence survival series. In the Bernoulli model $P=\Pi$ and $F_H=0$.

## Depends on

- [Finite-state Markov chain with a given transition matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Stationary chain](pattern-occurrence-moments/is-stationary-chain.md): the law $\pi$ and transition matrix $P$.
- [Chain weight of a word](pattern-occurrence-moments/markov-prob.md): the pattern probability $p$.
- [Pattern match at an offset](../../../ComputerScience/string-algorithms/string-matching-problem/match-at.md)
- [Number of pattern occurrences](pattern-occurrence-moments/occurrences.md): the count $O_n$, including overlaps.
- [Weighted autocorrelation of a pattern in a Markov text](weighted-markov-pattern-autocorrelation.md)
- [Ergodic finite Markov chain](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/is-ergodic.md): the primitive transition matrix $P$.

## Proof depends on

- [Conditional match probabilities for overlapping copies](../markov-autocorrelation/markov-autocorrelation-coeff-joint-match.md): for zero-based starts $t$ and $t+j$ with $0\le j<m$ and $t+j+m\le n$, use $[z^j]A_H(z)$ for the probability of a match at $t+j$ given one at $t$. Unlike the next-gap event, this allows intervening matches.
- [Matrix powers as sums of walk weights](../../../GraphTheory/algebraic-graph-theory/part-01/adj-matrix-pow-weighted-walk-sum.md): for starts $j\ge m$ positions apart, use $(P^{j-m+1})_{h_m,h_1}$ to sum the product weights of all walks of length $j-m+1$ from the last letter of one copy to the first letter of the other.

## Sources

- ATLAS, `MathlibExt/Combinatorics/Words/PatternOccurrenceMoments.lean`, `IsStationaryChain`, `markovProb` and `occurrences` (text model and count).
- ATLAS, `MathlibExt/Combinatorics/Words/MarkovAutocorrelation.lean`, `markovAutocorrelation` and `markovAutocorrelation_coeff_joint_match` (polynomial and overlapping windows), and `MathlibExt/LinearAlgebra/Matrix/AdjMatrixPowWalk.lean`, `adjMatrix_pow_weighted_walk_sum` (transition weights).
- M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian Sequence*, Algorithmica 22 (1998), 631–649, Theorem 2.1, equations (6)–(12), and §§3.1–3.2 (not read; unverified), <https://doi.org/10.1007/PL00009244> ([author copy](https://www.cs.purdue.edu/homes/spa/papers/frequency.ps)). The source's positive-count convention in equation (5) (not read; unverified) is kept separate from the zero-count term.
