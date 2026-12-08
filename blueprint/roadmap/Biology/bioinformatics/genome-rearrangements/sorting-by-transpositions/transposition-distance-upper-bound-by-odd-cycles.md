# Transposition distance upper bound by odd cycles

This page asks how many transpositions always suffice to sort a permutation. The answer is measured by the number of odd cycles of its Bafna–Pevzner cycle graph, and it comes from an algebraic approach to Sorting by Transpositions.

Let $S_n$ be the symmetric group: the set of all permutations $\pi = [\pi_1\;\pi_2\dots\pi_n]$ of $\{1,\dots,n\}$, with identity $\iota = [1\;2\dots n]$. A *transposition* exchanges two adjacent blocks of a permutation $\pi \in S_n$, modelling the swap of two adjacent gene blocks in a chromosome: for $1 \le i < j < k \le n+1$, $\rho(i,j,k)$ turns $\pi$ into $[\pi_1\dots\pi_{i-1}\;\pi_j\dots\pi_{k-1}\;\pi_i\dots\pi_{j-1}\;\pi_k\dots\pi_n]$. The *transposition distance* $d_t(\pi)$ is the least number of transpositions turning $\pi$ into the identity.

The *cycle graph* $G(\pi)$ of Bafna and Pevzner extends $\pi$ by $\pi_0 = 0$ and $\pi_{n+1} = n+1$. Its vertices are $+0, -1, +1, \dots, -n, +n, -(n+1)$. Its black edges join $-\pi_i$ to $+\pi_{i-1}$ for $1 \le i \le n+1$, and its gray edges join $+i$ to $-(i+1)$ for $0 \le i \le n$. Each vertex meets one black and one gray edge, so $G(\pi)$ splits uniquely into alternating cycles. A cycle is *odd* when it has an odd number of black edges. Let $c_{odd}(\pi)$ be the number of odd cycles of the Bafna–Pevzner cycle graph of $\pi$ (the alternating cycles of its breakpoint graph with an odd number of black edges). Here $\lfloor x \rfloor$ is the greatest integer at most $x$, and $a \bmod 16$ is the remainder of $a$ on division by $16$.

**Theorem.** For every $\pi \in S_n$,

$$
d_t(\pi) \;\le\; 11 \left\lfloor \frac{n+1-c_{odd}(\pi)}{16} \right\rfloor + \left\lfloor \frac{3\big((n+1-c_{odd}(\pi)) \bmod 16\big)}{4} \right\rfloor .
$$

## Depends on

- [Odd Cycles](odd-cycles.md)

## Proof depends on

None.

## Expansion

The upper bound encodes $\pi$ algebraically as the even permutation $\sigma\pi^{-1}$ and transpositions as applicable $3$-cycles; a case analysis shows that whenever the norm of $\sigma\pi^{-1}$ is at least $8$ there is a sequence of $11$ transpositions raising $c_{odd}$ by $16$ (an $\tfrac{11}{8}$-sequence), and the remainder is finished with $2$-moves of ratio $\tfrac32$.

## Sources

- L. A. G. Silva, L. A. B. Kowada, N. R. Rocco and M. E. M. T. Walter, *A new 1.375-approximation algorithm for Sorting By Transpositions*, arXiv:2001.11570, Theorem 36. <https://doi.org/10.48550/arXiv.2001.11570> Published version: Algorithms for Molecular Biology 17 (2022) 1, <https://doi.org/10.1186/s13015-022-00205-z>.
