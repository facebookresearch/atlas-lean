# Cole's theorem: O(log n)-time deterministic EREW PRAM parallel merge sort

Comparison-based sorting of $n$ elements can be executed deterministically in optimal $O(\log n)$ parallel time using $n$ processors (hence optimal $O(n \log n)$ total work) even on the weakest exclusive-read exclusive-write (EREW) PRAM model.

**Theorem (Cole, 1988).** Given an array of $n$ elements from a totally ordered set, there exists a deterministic algorithm on an $n$-processor EREW PRAM (and a simpler CREW PRAM variant) that sorts all $n$ elements in worst-case parallel time

$$
O(\log n)
$$

with optimal total work $O(n \log n)$.

## Depends on

- [EREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/erew.md)
- [CREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/crew.md)

## Proof depends on

- [EREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/erew.md)
- [CREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/crew.md)

## Expansion

Formalize pipelined merge sort on a complete binary tree of height $\log_2 n$ where each internal node maintains an evolving sorted sample $L_v(t)$ of its leaves' elements and merges samples from its two children $u, w$ at every stage $t$. Define the $c$-cover property between successive sample arrays (every interval between adjacent elements of $S_1$ contains at most $c$ elements of $S_2$) and prove Cole's pipelining invariants: (1) given cross-ranks between $L_u(t-1)$ and $L_w(t-1)$ and the $3$-cover property, merging $L_u(t)$ and $L_w(t)$ and updating cross-ranks takes $O(1)$ parallel time per node on a CREW PRAM; (2) each node completes its full sorted array in $3 \cdot \mathrm{height}(v)$ stages, yielding $O(\log n)$ total time; and (3) eliminate concurrent reads via bounded-fan-out pointer-copying / rank-splitting to achieve EREW PRAM execution in $O(\log n)$ time with $O(n)$ processors.

## Sources

- R. Cole, "Parallel merge sort", *SIAM Journal on Computing* 17(4) (1988), 770–785 (conference version: *FOCS 1986*, 511–516).
