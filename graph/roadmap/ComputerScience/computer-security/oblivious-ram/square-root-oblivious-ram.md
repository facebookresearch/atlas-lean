# The square-root oblivious RAM simulation

Shuffling memory with a secret random permutation, keeping recently used words in a scanned shelter, and reshuffling every $\sqrt m$ accesses simulates any RAM with $m$ words obliviously, up to a small tag-collision probability, with amortized overhead $O(\sqrt m \log^2 m)$.

Let the positive integer $m$ be the number of virtual words, known in advance. Each virtual access fetches and then stores one word. For the epoch length and shelter size this page uses $s=\lceil\sqrt m\rceil$, so $s=\sqrt m$ for square $m$ and the rounding is upwards otherwise. The simulating probabilistic RAM uses $m+2s$ words. Its first $n=m+s$ words form the *permuted memory*, with $m$ real words and $s$ dummies. The remaining $s$ words form the *shelter*. For $m=1$ there is one access per epoch and one dummy.

Take $0<\varepsilon\le 1$ with $L=n^2/\varepsilon$ integral, with words wide enough to store the tags alongside their records. This page uses independent oracle tags in different epochs, numbers accesses within an epoch from $1$ and takes Batcher's network to be the odd-even merge sorter. The following steps describe one full epoch; a computation that halts earlier stops after its last request.

1. Start with an empty shelter. Draw a uniform random function $\tau$ from the oracle, tagging each word $i$ with $\tau(i)\in\{1,\ldots,L\}$. Shuffle the $n$ words by sorting these tags with Batcher's sorting network. Conditional on distinct tags, the destination $\pi(i)$ is the rank of $\tau(i)$ and $\pi$ is a uniform random permutation.
2. At step $j\in\{1,\ldots,s\}$, let $i\in\{1,\ldots,m\}$ be the requested address. Scan the entire shelter. If $i$ is absent, search the permuted memory for $\tau(i)$ by binary search for the first occurrence, with positions shifted to start at $1$: lower-bound search with its midpoint rule, then one comparison at the position reached. If it is present, use the sheltered value and search instead for the dummy tag $\tau(m+j)$. Scan the entire shelter again, updating the entry for $i$ or inserting it in the first empty slot.
3. Obliviously sort all $m+2s$ words by virtual address with Batcher's sorting network, placing a sheltered copy before its old copy and treating empty slots and dummies as having address $+\infty$. A fixed scan marks the superseded copies as dummies. Sort again by address with the same network, with dummies last.

**Theorem.** Conditioned on the tags of every epoch being distinct (in each epoch they collide with probability at most $\varepsilon$), the distribution of the actual access pattern depends only on the number of virtual accesses; and the scheme makes $O(\sqrt m \log^2 m)$ actual accesses per virtual access, amortized over an epoch.

**Obliviousness.** The sorts and scans follow fixed address sequences. Distinctness concerns the *endpoints* of the binary searches, not their intermediate probes. Conditional on distinct tags, for any fixed sequence of $s$ requests the endpoints are sampled uniformly without replacement from the $n$ positions. Given an endpoint, the other probes in that search are determined.

**Cost.** The shuffle and write-back each cost $O(m\log^2 m)$ accesses. Each request needs two scans of $s$ words and $O(\log n)$ search probes. The amortized bound is for a full epoch, as $m$ grows. The source takes $\varepsilon = 2^{-2k}$, where $k$ is the parameter of the simulated RAM, whose memory has $2^k$ words.

The hierarchical construction of the same paper improves the overhead to $O((\log t)^3)$ for simulating $t$ steps.

## Depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)
- [Oblivious sorting with a fixed access pattern](fixed-pattern-oblivious-sort.md)
- [Shuffling by sorting random tags](shuffling-by-sorting-random-tags.md)
- [The ranking permutation](../../sorting-and-searching/sorting-networks/sorting-networks-and-the-zero-one-principle/rank-perm.md) with indices and ranks shifted to start at $1$.
- [Batcher's odd-even merge sorting network](../../sorting-and-searching/sorting-networks/batcher-odd-even-mergesort/odd-even-sorter.md)
- [Collision probability](../../cryptography/hash-functions/birthday-bound/collision-prob.md)
- [Binary search for the first occurrence](../../sorting-and-searching/binary-search/binary-search-first.md) with positions shifted to start at $1$, on the permuted memory, whose tags are in increasing order after the shuffle.
- [Lower-bound search](../../sorting-and-searching/binary-search/lower-bound.md), the search that binary search for the first occurrence runs before its last comparison.

## Proof depends on

- [Batcher's odd-even merge sort sorts every input over every linear order](../../sorting-and-searching/sorting-networks/batcher-odd-even-mergesort/odd-even-sorter-sorts.md)
- [Size of Batcher's odd-even merge sort](../../sorting-and-searching/sorting-networks/batcher-odd-even-mergesort/length-odd-even-sort-n.md)
- [The output of a comparator network is a permutation of its input](../../sorting-and-searching/sorting-networks/sorting-networks-and-the-zero-one-principle/run-perm.md)
- [Birthday upper bound](../../cryptography/hash-functions/birthday-bound/collision-prob-le.md) with $n$ samples from $L$ tags.
- [Probability that a random permutation extends a partial assignment](../../cryptography/security-games/probabilistic-oracle-programs/random-permutation-extends-partial-assignment.md) for the ordered search endpoints.

## Expansion

- **Padding.** For each sort length $r \in \{n,m+2s\}$, let $p$ be least with $r\le 2^p$. Show that padding Batcher's network to $2^p$ wires with sentinels larger than all records and discarding the padding sorts the $r$ records with a fixed sequence of $O(r\log^2 r)$ comparisons. Show that every comparator touching a padding wire leaves the records and sentinels where they are, so that the padded sort needs no RAM words beyond the stated layout.
- **Tag ranks.** For the uniform random function $\tau$ above, show that conditional on injectivity the ranking permutation is uniform on all $n!$ permutations. The collision bound uses the birthday upper bound with $L=n^2/\varepsilon$.
- **One epoch.** For every fixed request sequence $(i_1,\ldots,i_s)$, put $x_j=i_j$ if $i_j$ has not occurred earlier and $x_j=m+j$ otherwise. Show that the searches end at $\pi(x_j)$ and, conditional on distinct tags, their ordered endpoints are uniform over all $s$-tuples of pairwise distinct positions, with uniform underlying $s$-subset. Verify that the probe sequence of each search is determined by its endpoint, for the search of [Binary search for the first occurrence](../../sorting-and-searching/binary-search/binary-search-first.md): on tags in increasing order, each comparison of the [Lower-bound search](../../sorting-and-searching/binary-search/lower-bound.md) it runs is decided by the position where that search ends, and the last comparison is made at that position.

## Related topics

- [The Goldreich–Ostrovsky lower bound for oblivious simulation](goldreich-ostrovsky-lower-bound-for-oblivious-simulation.md)

## Sources

- O. Goldreich and R. Ostrovsky, *Software Protection and Simulation on Oblivious RAMs*, Journal of the ACM 43(3), 1996, pp. 431–473, read in the [authors' copy](https://web.cs.ucla.edu/~rafail/PUBLIC/09JACM.pdf), with the page numbers printed on that copy: §4.1, pp. 20–21 (layout, dummy selection and uniform subsets), §4.2, pp. 22–23 (tags, sorting, binary search and the two-sort write-back), §4.3, pp. 23–24, including footnotes 15–16 (successive search endpoints, cost and variable shelter size), and §5, Theorem 3, p. 24 (hierarchical simulation).
- [Z. Chang, D. Xie and F. Li, *Oblivious RAM: A Dissection and Experimental Evaluation*, Proceedings of the VLDB Endowment 9(12), 2016](https://users.cs.utah.edu/~lifeifei/papers/oramvldb16.pdf), §§3–4.1, PDF pp. 2–4, especially Algorithm 1, lines 5–14 (one-based dummy index and the choice of real or dummy block).
- The journal's own file of the same article, [Journal of the ACM 43(3), 1996, pp. 431–473](https://doi.org/10.1145/233551.233553), §§4–5 (not read; unverified).
- K. E. Batcher, *Sorting Networks and Their Applications*, AFIPS Spring Joint Computer Conference, 1968, pp. 307–314 (not read; unverified).
