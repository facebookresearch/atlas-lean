# Running time of the 1.375 sorting algorithm

This page concerns the algebraic algorithm of Silva, Kowada, Rocco and Walter for Sorting by Transpositions. It asks how its running time grows with the length $n$ of the input permutation.

Let $S_n$ be the symmetric group: the set of all permutations $\pi = [\pi_1\;\pi_2\dots\pi_n]$ of $\{1,\dots,n\}$, with identity $\iota = [1\;2\dots n]$. A *transposition* exchanges two adjacent blocks of a permutation $\pi \in S_n$, modelling the swap of two adjacent gene blocks in a chromosome: for $1 \le i < j < k \le n+1$, $\rho(i,j,k)$ turns $\pi$ into $[\pi_1\dots\pi_{i-1}\;\pi_j\dots\pi_{k-1}\;\pi_i\dots\pi_{j-1}\;\pi_k\dots\pi_n]$.

The *cycle graph* $G(\pi)$ of Bafna and Pevzner extends $\pi$ by $\pi_0 = 0$ and $\pi_{n+1} = n+1$. Its black edges join $-\pi_i$ to $+\pi_{i-1}$ for $1 \le i \le n+1$, and its gray edges join $+i$ to $-(i+1)$ for $0 \le i \le n$, so $G(\pi)$ splits uniquely into alternating cycles. Let $c_{odd}(\pi)$ be the number of its cycles with an odd number of black edges. A *$\mu$-move* is a transposition that changes $c_{odd}$ by $\mu$. An *$(x,y)$-sequence* is a sequence of $x$ transpositions that raises $c_{odd}$ by $2y$; it is an *$\tfrac{11}{8}$-sequence* when $x/y \le 11/8$ and a *$\tfrac32$-sequence* when $x/y \le 3/2$.

Let $\mathcal{A}$ be Algorithm 1 (`sbt1375`) of the source. It writes $\pi$ as the cycle $\bar\pi = (0\;\pi_1\dots\pi_n)$ and applies each transposition as a $3$-cycle $(a\;b\;c)$ whose symbols occur in $\bar\pi$ in this cyclic order; the cycles of $(0\;1\dots n)\bar\pi^{-1}$ are those of $G(\pi)$. The algorithm (1) applies a $(2,2)$-sequence if one exists; (2) applies $2$-moves while $G(\pi)$ has a cycle with an even number of black edges; (3) repeatedly applies $2$-moves, $(4,3)$-sequences or $\tfrac{11}{8}$-sequences found by case analysis of configurations of cycles, setting aside configurations that allow none until their total $3$-norm (the least number of $3$-cycles whose product is that part of $(0\;1\dots n)\bar\pi^{-1}$) reaches $8$; (4) finishes with $\tfrac32$-sequences until $\pi = \iota$. An algorithm is *$O(n^6)$-time* when, for some constant $C$, it halts after at most $C n^6$ steps on every $\pi \in S_n$.

**Theorem.** The algorithm $\mathcal{A}$ is an $O(n^6)$-time algorithm.

## Depends on

- [Odd Cycles](odd-cycles.md)

## Proof depends on

None.

## Sources

- L. A. G. Silva, L. A. B. Kowada, N. R. Rocco and M. E. M. T. Walter, *A new 1.375-approximation algorithm for Sorting By Transpositions*, arXiv:2001.11570, Theorem 38. <https://doi.org/10.48550/arXiv.2001.11570> Published version: Algorithms for Molecular Biology 17 (2022) 1, <https://doi.org/10.1186/s13015-022-00205-z>.
