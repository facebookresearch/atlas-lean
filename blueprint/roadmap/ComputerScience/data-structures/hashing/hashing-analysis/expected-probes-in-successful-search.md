# Expected probes in a successful open-addressing search

Start with an empty open-addressing table of $m$ slots and insert $1\le n<m$ distinct keys in a fixed order, without deletions. Each key uses its own uniformly random permutation of the slots, independent of the other keys' permutations and unchanged between insertion and lookup. Choose one of the stored keys uniformly and independently of the permutations. With load $\alpha=n/m$, the expected number of slots inspected by lookup, including the slot containing the key, is at most

$$
\frac{1}{\alpha}\ln\frac{1}{1-\alpha}.
$$

This is an average over stored keys, not a bound for each fixed stored key. The model is uniform probing, not linear probing with a uniformly random starting slot.

## Depends on

- [Empty open-addressing table](../open-addressing/empty.md)
- [Insertion into an open-addressing table](../open-addressing/insert.md)
- [Lookup in an open-addressing table](../open-addressing/lookup.md)
- [Uniformly random rearrangement of a list](../../../algorithm-design-and-optimization/randomized-algorithms/average-case-running-time/uniform-permutation.md)
- [Expected running time](../../../algorithm-design-and-optimization/randomized-algorithms/average-case-running-time/expected-time.md), for the expectation of a finite probe count.

## Proof depends on

- [Expected probes in an unsuccessful open-addressing search](expected-probes-in-unsuccessful-search.md)

## Proof sketch

A key inserted when $i$ slots are occupied uses a permutation independent of those slots. Its insertion probes up to and including the first empty slot, just as an unsuccessful search for that key would at that point. All earlier probed slots stay occupied, and the chosen slot still holds the key because subsequent insertions of distinct keys do not move it. Thus its later successful lookup uses exactly its insertion probe count. Applying the unsuccessful-search bound at load $i/m$ gives an upper bound of $1/(1-i/m)$ for that key's mean. Averaging over $i=0,\ldots,n-1$ and using the left-endpoint sum for the increasing function $1/(1-x/m)$ gives

$$
\frac{1}{n}\sum_{i=0}^{n-1}\frac{1}{1-i/m}
\le \frac{1}{n}\int_0^n \frac{dx}{1-x/m}
= \frac{1}{\alpha}\ln\frac{1}{1-\alpha}.
$$

## Sources

- Northeastern CS5800, [Open Addressing (CLRS 4th ed., §11.4)](https://www.ccs.neu.edu/home/vip/teach/Algorithms/7_hash_RBtree_simpleDS/open_addressing/open_addressing_notes.pdf), §2.4, Theorem 2.
