# Expected probes in an unsuccessful open-addressing search

Consider an open-addressing table with $m\ge 1$ slots, of which $n<m$ are occupied. Fix an absent query key whose probe sequence is a uniformly random permutation of the slots, independent of the occupied set. Count each slot inspected by lookup, including the first empty slot where it stops. With load $\alpha=n/m$, the expected number of probes is at most $1/(1-\alpha)$. This includes the empty table, where lookup takes one probe.

## Expansion

Statement prerequisites:

- [Open-addressing hash table](../open-addressing/open-addressing.md)
- [Lookup in an open-addressing table](../open-addressing/lookup.md)
- [Uniformly random rearrangement of a list](../../../algorithm-design-and-optimization/randomized-algorithms/average-case-running-time/uniform-permutation.md)
- [Expected running time](../../../algorithm-design-and-optimization/randomized-algorithms/average-case-running-time/expected-time.md), for the expectation of a finite probe count.

Proof prerequisites:

- [Probe-prefix bound for open addressing](../open-addressing/first-k-probes-bound.md)
- [Sum of a convergent geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Proof sketch

Condition on the occupied set. For $k<m$, more than $k$ probes are needed exactly when the first $k$ slots in the permutation are all occupied. The probe-prefix bound, divided by $m!$, bounds this probability by $\alpha^k$. For $k\ge m$ the probability is zero. A positive integer probe count $T$ is the sum of the indicators of $T>k$ over $k\ge 0$. Taking expectations and extending the resulting finite upper bound to the geometric series gives $\mathbb E[T]\le\sum_{k\ge 0}\alpha^k=1/(1-\alpha)$, with the $k=0$ term equal to $1$ even when $\alpha=0$.

## Sources

- Northeastern CS5800, [Open Addressing (CLRS 4th ed., §11.4)](https://www.ccs.neu.edu/home/vip/teach/Algorithms/7_hash_RBtree_simpleDS/open_addressing/open_addressing_notes.pdf), §2.4, Theorem 1.
- MIT 6.006, Fall 2011, [Lecture 10: Open Addressing](https://ocw.mit.edu/courses/6-006-introduction-to-algorithms-fall-2011/resources/mit6_006f11_lec10/), “Uniform Hashing Assumption” and the following proof.
