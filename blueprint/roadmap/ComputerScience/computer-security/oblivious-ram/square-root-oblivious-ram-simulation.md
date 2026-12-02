# The square-root oblivious RAM simulation

Shuffling memory with a secret random permutation, keeping recently used words in a scanned shelter, and reshuffling every $\sqrt m$ accesses simulates any RAM with $m$ words obliviously with amortized overhead $O(\sqrt m \log^2 m)$.

Let a RAM use $m$ memory words, known in advance, and treat every virtual access as a fetch followed by a store to one word. The simulating probabilistic RAM, with access to a random oracle, has $m + 2\sqrt m$ words: $m + \sqrt m$ words of *permuted memory* holding the $m$ virtual words and $\sqrt m$ dummy words, and $\sqrt m$ words of *shelter*. It proceeds in epochs of $\sqrt m$ virtual accesses:

1. Choose a uniformly random permutation $\pi$ of $\{1, \dots, m + \sqrt m\}$ (by tagging words with oracle values and sorting by tag) and obliviously move virtual word $i$ to actual word $\pi(i)$, using Batcher's sorting network, whose sequence of compared positions is fixed.
2. For the $j$-th virtual access of the epoch, to word $i$: scan the whole shelter; if word $i$ is not there, access actual word $\pi(i)$, otherwise access the dummy word $\pi(m + j)$; then write the updated value into the shelter by scanning it again.
3. At the end of the epoch, obliviously write the shelter back into permuted memory, again by sorting.

**Obliviousness.** Steps 1 and 3 and the shelter scans have fixed access patterns. The $\sqrt m$ accesses to permuted memory in an epoch touch distinct locations, and for every sequence of $\sqrt m$ virtual accesses they are uniformly distributed over the $\sqrt m$-subsets of $\{1, \dots, m + \sqrt m\}$, the distribution being induced by $\pi$; hence they carry no information about the virtual accesses. (Choosing tags at random tolerates a small, fixed probability of a tag collision.)

**Cost.** Steps 1 and 3 take $O(m \log^2 m)$ actual accesses each, the number of comparators of Batcher's network; each virtual access in step 2 takes $2\sqrt m + \log_2(m + \sqrt m) = O(\sqrt m)$ accesses. Over an epoch of $\sqrt m$ virtual accesses this is an amortized overhead of $O(\sqrt m \log^2 m)$.

The hierarchical construction of the same paper improves the overhead to $O((\log t)^3)$ for simulating $t$ steps, which the lower bound of $\Omega(\log t)$ average overhead shows cannot be brought below logarithmic.

## Depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)
- [The Goldreich–Ostrovsky lower bound for oblivious simulation](goldreich-ostrovsky-lower-bound-for-oblivious-simulation.md)

## Proof depends on

- [Batcher's odd-even merge sort sorts every input over every linear order](../../sorting-and-searching/sorting-networks/batcher-odd-even-mergesort/odd-even-sorter-sorts.md)
- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Expansion

- Oblivious permutation step: tagging with oracle values and sorting with Batcher's network realises a uniformly random permutation except with the tolerated tag-collision probability, with a fixed access pattern.
- Uniformity lemma: within an epoch, the sqrt(m) permuted-memory accesses are distinct and uniformly distributed over sqrt(m)-subsets for every virtual access sequence.
- Comparator count of Batcher's odd-even merge sort on N wires is O(N log^2 N).

## Sources

- [O. Goldreich and R. Ostrovsky, "Software protection and simulation on oblivious RAMs", *Journal of the ACM* 43(3):431–473, 1996](https://doi.org/10.1145/233551.233553): Section 4 (the "square root" solution): Section 4.1 (memory layout $m + 2\sqrt m$, epochs, shelter, dummy words, Steps (1)–(3)), Section 4.2 (random permutation by oracle tags and sorting; Batcher's network) and Section 4.3 (obliviousness and the $O(\sqrt m \log^2 m)$ amortized overhead); Section 5, Theorem 3 (hierarchical $O((\log t)^3)$ overhead); Section 6, Theorem 6
