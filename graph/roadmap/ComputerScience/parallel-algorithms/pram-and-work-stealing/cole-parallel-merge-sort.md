# Cole's theorem: work-optimal O(log n)-time EREW PRAM parallel merge sort

Comparison sorting of $n$ keys can be performed in optimal logarithmic parallel time $O(\log n)$ with $n$ processors on the weakest PRAM model (Exclusive-Read Exclusive-Write), achieving optimal $O(n \log n)$ total work.

**Theorem (Cole, 1988).** Given $n$ keys from a linearly ordered set, there exists a deterministic parallel comparison-sorting algorithm running in time

$$
O(\log n)
$$

using $n$ processors (hence optimal work $O(n \log n)$) on both the CREW PRAM and the EREW PRAM.

## Depends on

- [EREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/erew.md)
- [CREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/crew.md)

## Proof depends on

None.

## Expansion

Formalize pipelined merge sort on a complete binary tree of height $\lceil \log_2 n \rceil$ where each internal node maintains a sorted sample array $L_t(v)$ that grows by a factor of $2$ per constant-time stage (keeping every $4$-th item from its children's samples until complete, then every $2$-nd, then all). Prove Cole's $3$-cover invariant: for every stage $t$, $L_t(v)$ is a $3$-cover of $L_{t+1}(v)$ (at most $3$ items of $L_{t+1}(v)$ lie between consecutive items of $L_t(v)$), so cross-ranks between the two children's new samples can be updated in $O(1)$ time per element on a CREW PRAM using only the previous stage's cross-ranks. Add the EREW rank-broadcast elimination (bounding simultaneous reads per sample element to $O(1)$ via balanced sample-block scheduling) to prove $O(\log n)$ time with $n$ processors on EREW PRAM.

## Sources

- R. Cole, "Parallel merge sort", *SIAM Journal on Computing* 17(4) (1988), 770–785 (conference version: *FOCS 1986*, 511–516).
