# Odd-cycle upper bound on the transposition distance

A *transposition* exchanges two adjacent blocks of a permutation $\pi \in S_n$, modelling the swap of two adjacent gene blocks in a chromosome. The *transposition distance* $d_t(\pi)$ is the least number of transpositions turning $\pi$ into the identity, and the *transposition diameter* is $TD(n) = \max_{\pi \in S_n} d_t(\pi)$. Let $c_{odd}(\pi)$ be the number of odd cycles of the Bafna–Pevzner cycle graph of $\pi$ (the alternating cycles of its breakpoint graph with an odd number of black edges).

**Theorem.** For every $\pi \in S_n$,

$$
\frac{n+1-c_{odd}(\pi)}{2} \;\le\; d_t(\pi) \;\le\; 11 \left\lfloor \frac{n+1-c_{odd}(\pi)}{16} \right\rfloor + \left\lfloor \frac{3\big((n+1-c_{odd}(\pi)) \bmod 16\big)}{4} \right\rfloor .
$$

Since the right-hand side is nondecreasing in $n+1-c_{odd}(\pi)$, this gives $TD(n) \le 11 \lfloor n/16 \rfloor + \lfloor 3(n \bmod 16)/4 \rfloor$ for even $n$, where $n+1-c_{odd}(\pi)$ is even and hence at most $n$. For odd $n$ it gives only $TD(n) \le 11 \lfloor (n+1)/16 \rfloor + \lfloor 3((n+1) \bmod 16)/4 \rfloor$, because $c_{odd}(\pi)=0$ can occur (for $\pi=321$ the cycle graph consists of two cycles with two black edges each); the source's Corollary 37 states the even-$n$ form for all $n$. Moreover, an $O(n^6)$-time algorithm sorts every permutation within a factor $1.375$ of $d_t(\pi)$ without first transforming $\pi$ into a simple permutation.

## Depends on

- [Odd Cycles](odd-cycles.md)

## Expansion

The lower bound (Bafna and Pevzner) holds because one transposition raises $c_{odd}$ by at most $2$ and the identity has $n+1$ odd cycles. The upper bound encodes $\pi$ algebraically as the even permutation $\sigma\pi^{-1}$ and transpositions as applicable $3$-cycles; a case analysis shows that whenever the norm of $\sigma\pi^{-1}$ is at least $8$ there is a sequence of $11$ transpositions raising $c_{odd}$ by $16$ (an $\tfrac{11}{8}$-sequence), and the remainder is finished with $2$-moves of ratio $\tfrac32$. The quotient of the two bounds is not uniformly at most $1.375$ (for $n+1-c_{odd}(\pi)=4$ it is $3/2$); it tends to $11/8$ as $n+1-c_{odd}(\pi)$ grows, since each $\tfrac{11}{8}$-sequence spends $11$ transpositions where the lower bound charges $8$. The approximation factor $1.375$ for every permutation (Theorem 39) needs the algorithm's first step: it applies a $(2,2)$-sequence (two transpositions that are both $2$-moves) when one exists, and otherwise, apart from the trivial case of a single oriented $3$-cycle, the lower bound can be raised by one; with this the ratio is at most $\tfrac{11}{8}$ in every residue class (Table 1 of the source).

## Sources

- L. A. G. Silva, L. A. B. Kowada, N. R. Rocco and M. E. M. T. Walter, *A new 1.375-approximation algorithm for Sorting By Transpositions*, arXiv:2001.11570, Theorems 3, 36, 38 and 39 and Corollary 37. <https://doi.org/10.48550/arXiv.2001.11570> Published version: Algorithms for Molecular Biology 17 (2022) 1, <https://doi.org/10.1186/s13015-022-00205-z>.
