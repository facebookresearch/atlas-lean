# Upper bound on the transposition diameter

This page concerns the transposition diameter, which is the largest transposition distance over all permutations of a given length. It bounds the diameter from above by using the odd-cycle upper bound on the transposition distance.

Let $S_n$ be the symmetric group: the set of all permutations $\pi = [\pi_1\;\pi_2\dots\pi_n]$ of $\{1,\dots,n\}$, with identity $\iota = [1\;2\dots n]$. A *transposition* exchanges two adjacent blocks of a permutation $\pi \in S_n$, modelling the swap of two adjacent gene blocks in a chromosome: for $1 \le i < j < k \le n+1$, $\rho(i,j,k)$ turns $\pi$ into $[\pi_1\dots\pi_{i-1}\;\pi_j\dots\pi_{k-1}\;\pi_i\dots\pi_{j-1}\;\pi_k\dots\pi_n]$. The *transposition distance* $d_t(\pi)$ is the least number of transpositions turning $\pi$ into the identity, and the *transposition diameter* is $TD(n) = \max_{\pi \in S_n} d_t(\pi)$. Here $\lfloor x \rfloor$ is the greatest integer at most $x$, and $a \bmod 16$ is the remainder of $a$ on division by $16$.

The proof uses $c_{odd}(\pi)$, the number of odd cycles of the Bafna–Pevzner cycle graph of $\pi$ (the alternating cycles of its breakpoint graph with an odd number of black edges). That graph extends $\pi$ by $\pi_0 = 0$ and $\pi_{n+1} = n+1$, joins $-\pi_i$ to $+\pi_{i-1}$ by black edges for $1 \le i \le n+1$, and joins $+i$ to $-(i+1)$ by gray edges for $0 \le i \le n$.

**Theorem.** $TD(n) \le 11 \lfloor n/16 \rfloor + \lfloor 3(n \bmod 16)/4 \rfloor$ for even $n$, and $TD(n) \le 11 \lfloor (n+1)/16 \rfloor + \lfloor 3((n+1) \bmod 16)/4 \rfloor$ for odd $n$.

## Depends on

None.

## Proof depends on

- [Odd Cycles](odd-cycles.md)
- [Transposition distance upper bound by odd cycles](transposition-distance-upper-bound-by-odd-cycles.md)

## Expansion

Since the right-hand side of the odd-cycle upper bound is nondecreasing in $n+1-c_{odd}(\pi)$, it gives the even-$n$ bound, where $n+1-c_{odd}(\pi)$ is even and hence at most $n$. For odd $n$ it gives only the weaker bound, because $c_{odd}(\pi)=0$ can occur (for $\pi=321$ the cycle graph consists of two cycles with two black edges each); the source's Corollary 37 states the even-$n$ form for all $n$.

## Sources

- L. A. G. Silva, L. A. B. Kowada, N. R. Rocco and M. E. M. T. Walter, *A new 1.375-approximation algorithm for Sorting By Transpositions*, arXiv:2001.11570, Corollary 37. <https://doi.org/10.48550/arXiv.2001.11570> Published version: Algorithms for Molecular Biology 17 (2022) 1, <https://doi.org/10.1186/s13015-022-00205-z>.
