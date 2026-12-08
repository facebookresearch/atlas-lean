# Bafna–Pevzner transposition distance lower bound

This page bounds from below the number of transpositions needed to sort a permutation. The bound uses the odd cycles of the Bafna–Pevzner cycle graph, a classical tool of genome rearrangement.

Let $S_n$ be the symmetric group: the set of all permutations $\pi = [\pi_1\;\pi_2\dots\pi_n]$ of $\{1,\dots,n\}$, with identity $\iota = [1\;2\dots n]$. A *transposition* exchanges two adjacent blocks of a permutation $\pi \in S_n$, modelling the swap of two adjacent gene blocks in a chromosome: for $1 \le i < j < k \le n+1$, $\rho(i,j,k)$ turns $\pi$ into $[\pi_1\dots\pi_{i-1}\;\pi_j\dots\pi_{k-1}\;\pi_i\dots\pi_{j-1}\;\pi_k\dots\pi_n]$. The *transposition distance* $d_t(\pi)$ is the least number of transpositions turning $\pi$ into the identity.

The *cycle graph* $G(\pi)$ of Bafna and Pevzner extends $\pi$ by $\pi_0 = 0$ and $\pi_{n+1} = n+1$. Its vertices are $+0, -1, +1, \dots, -n, +n, -(n+1)$. Its black edges join $-\pi_i$ to $+\pi_{i-1}$ for $1 \le i \le n+1$, and its gray edges join $+i$ to $-(i+1)$ for $0 \le i \le n$. Each vertex meets one black and one gray edge, so $G(\pi)$ splits uniquely into alternating cycles. A cycle is *odd* when it has an odd number of black edges. Let $c_{odd}(\pi)$ be the number of odd cycles of the Bafna–Pevzner cycle graph of $\pi$ (the alternating cycles of its breakpoint graph with an odd number of black edges).

**Theorem.** For every $\pi \in S_n$,

$$
\frac{n+1-c_{odd}(\pi)}{2} \;\le\; d_t(\pi) .
$$

## Depends on

- [Odd Cycles](odd-cycles.md)

## Proof depends on

None.

## Expansion

The lower bound (Bafna and Pevzner) holds because one transposition raises $c_{odd}$ by at most $2$ and the identity has $n+1$ odd cycles.

## Sources

- L. A. G. Silva, L. A. B. Kowada, N. R. Rocco and M. E. M. T. Walter, *A new 1.375-approximation algorithm for Sorting By Transpositions*, arXiv:2001.11570, Theorem 3 (credited to Bafna and Pevzner), section Cycle graph. <https://doi.org/10.48550/arXiv.2001.11570> Published version: Algorithms for Molecular Biology 17 (2022) 1, <https://doi.org/10.1186/s13015-022-00205-z>.
