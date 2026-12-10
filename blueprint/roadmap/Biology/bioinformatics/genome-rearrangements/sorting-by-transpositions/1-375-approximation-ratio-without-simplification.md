# 1.375 approximation ratio without simplification

This page concerns the algebraic algorithm of Silva, Kowada, Rocco and Walter for Sorting by Transpositions. It asks how close to the transposition distance its output stays when it works on the permutation directly, without simplification.

Let $S_n$ be the symmetric group: the set of all permutations $\pi = [\pi_1\;\pi_2\dots\pi_n]$ of $\{1,\dots,n\}$, with identity $\iota = [1\;2\dots n]$. A *transposition* exchanges two adjacent blocks of a permutation $\pi \in S_n$, modelling the swap of two adjacent gene blocks in a chromosome: for $1 \le i < j < k \le n+1$, $\rho(i,j,k)$ turns $\pi$ into $[\pi_1\dots\pi_{i-1}\;\pi_j\dots\pi_{k-1}\;\pi_i\dots\pi_{j-1}\;\pi_k\dots\pi_n]$. The *transposition distance* $d_t(\pi)$ is the least number of transpositions turning $\pi$ into the identity.

The *cycle graph* $G(\pi)$ of Bafna and Pevzner extends $\pi$ by $\pi_0 = 0$ and $\pi_{n+1} = n+1$. Its black edges join $-\pi_i$ to $+\pi_{i-1}$ for $1 \le i \le n+1$, and its gray edges join $+i$ to $-(i+1)$ for $0 \le i \le n$, so $G(\pi)$ splits uniquely into alternating cycles. Let $c_{odd}(\pi)$ be the number of its cycles with an odd number of black edges. A permutation is *simple* when every cycle of its cycle graph has at most three black edges. *Simplification* inserts new elements into $\pi$ to produce a simple permutation $\hat\pi$ with the same value of $n+1-c_{odd}$, and a sorting of $\hat\pi$ can be mimicked on $\pi$. A *$\mu$-move* is a transposition that changes $c_{odd}$ by $\mu$. An *$(x,y)$-sequence* is a sequence of $x$ transpositions that raises $c_{odd}$ by $2y$; it is an *$\tfrac{11}{8}$-sequence* when $x/y \le 11/8$ and a *$\tfrac32$-sequence* when $x/y \le 3/2$.

Let $\mathcal{A}$ be Algorithm 1 (`sbt1375`) of the source. It writes $\pi$ as the cycle $\bar\pi = (0\;\pi_1\dots\pi_n)$ and applies each transposition as a $3$-cycle $(a\;b\;c)$ whose symbols occur in $\bar\pi$ in this cyclic order; the cycles of $(0\;1\dots n)\bar\pi^{-1}$ are those of $G(\pi)$. The algorithm (1) applies a $(2,2)$-sequence if one exists; (2) applies $2$-moves while $G(\pi)$ has a cycle with an even number of black edges; (3) repeatedly applies $2$-moves, $(4,3)$-sequences or $\tfrac{11}{8}$-sequences found by case analysis of configurations of cycles, setting aside configurations that allow none until their total $3$-norm (the least number of $3$-cycles whose product is that part of $(0\;1\dots n)\bar\pi^{-1}$) reaches $8$; (4) finishes with $\tfrac32$-sequences until $\pi = \iota$. An algorithm sorts $\pi$ *within a factor $1.375$ of $d_t(\pi)$* when it turns $\pi$ into $\iota$ with at most $1.375\, d_t(\pi)$ transpositions.

That $\mathcal{A}$ is an $O(n^6)$-time algorithm, meaning that for some constant $C$ it halts after at most $C n^6$ steps on every $\pi \in S_n$, is the result of [Running time of the 1.375 sorting algorithm](running-time-of-the-1-375-sorting-algorithm.md). It is taken from there and is not claimed again here. The claim of this page is the approximation guarantee of $\mathcal{A}$.

**Theorem.** Run as $\mathcal{A}$, an $O(n^6)$-time algorithm sorts every permutation within a factor $1.375$ of $d_t(\pi)$ without first transforming $\pi$ into a simple permutation.

## Depends on

- [Odd Cycles](odd-cycles.md)
- [Running time of the 1.375 sorting algorithm](running-time-of-the-1-375-sorting-algorithm.md)

## Proof depends on

- [Bafna–Pevzner transposition distance lower bound](bafna-pevzner-transposition-distance-lower-bound.md)
- [Transposition distance upper bound by odd cycles](transposition-distance-upper-bound-by-odd-cycles.md)

## Expansion

The quotient of the odd-cycle upper bound $11 \lfloor (n+1-c_{odd}(\pi))/16 \rfloor + \lfloor 3((n+1-c_{odd}(\pi)) \bmod 16)/4 \rfloor$ by the lower bound $(n+1-c_{odd}(\pi))/2$ is not uniformly at most $1.375$ (for $n+1-c_{odd}(\pi)=4$ it is $3/2$); it tends to $11/8$ as $n+1-c_{odd}(\pi)$ grows, since each $\tfrac{11}{8}$-sequence spends $11$ transpositions where the lower bound charges $8$. The approximation factor $1.375$ for every permutation (Theorem 39) needs the algorithm's first step: it applies a $(2,2)$-sequence (two transpositions that are both $2$-moves) when one exists, and otherwise, apart from the trivial case of a single oriented $3$-cycle, the lower bound can be raised by one; with this the ratio is at most $\tfrac{11}{8}$ in every residue class (Table 1 of the source).

## Sources

- L. A. G. Silva, L. A. B. Kowada, N. R. Rocco and M. E. M. T. Walter, *A new 1.375-approximation algorithm for Sorting By Transpositions*, arXiv:2001.11570, Theorem 39. <https://doi.org/10.48550/arXiv.2001.11570> Published version: Algorithms for Molecular Biology 17 (2022) 1, <https://doi.org/10.1186/s13015-022-00205-z>.
