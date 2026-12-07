# The square-root oblivious RAM simulation

Shuffling memory with a secret random permutation, keeping recently used words in a scanned shelter, and reshuffling every $\sqrt m$ accesses simulates any RAM with $m$ words obliviously, up to a small tag-collision probability, with amortized overhead $O(\sqrt m \log^2 m)$.

Let a RAM use $m$ memory words, known in advance, and treat every virtual access as a fetch followed by a store to one word. The simulating probabilistic RAM, with access to a random oracle, has $m + 2\sqrt m$ words: $m + \sqrt m$ words of *permuted memory* holding the $m$ virtual words and $\sqrt m$ dummy words, and $\sqrt m$ words of *shelter*. Let $n = m + \sqrt m$. It proceeds in epochs of $\sqrt m$ virtual accesses:

1. Tag each of the $n$ words $i$ with an oracle value $\tau(i)$ drawn from $\{1, \dots, n^2/\varepsilon\}$, and obliviously sort the permuted memory by tag with Batcher's sorting network, whose sequence of compared positions is fixed. When the tags are distinct, word $i$ ends at position $\pi(i)$, the rank of $\tau(i)$, and $\pi$ is a uniformly random permutation.
2. For the $j$-th virtual access of the epoch, to word $i$: scan the whole shelter; if word $i$ is not there, find word $i$ by binary search for its tag $\tau(i)$ (ending at position $\pi(i)$), otherwise search in the same way for the dummy word $m + j$; then write the updated value into the shelter by scanning it again.
3. At the end of the epoch, obliviously write the shelter back into permuted memory, again by sorting.

**Theorem.** Conditioned on the tags of every epoch being distinct (in each epoch they collide with probability at most $\varepsilon$), the distribution of the actual access pattern depends only on the number of virtual accesses; and the scheme makes $O(\sqrt m \log^2 m)$ actual accesses per virtual access, amortized over an epoch.

Obliviousness: steps 1 and 3 and the shelter scans have fixed access patterns; in step 2 the epoch touches each element of permuted memory at most once, and when the tags are distinct, for every sequence of $\sqrt m$ virtual accesses the locations reached are uniformly distributed over the $\sqrt m$-subsets of $\{1, \dots, n\}$, the distribution being induced by $\pi$, while the other probes of each binary search are determined by the location it reaches.

Cost: steps 1 and 3 take $O(m \log^2 m)$ actual accesses each, the number of comparators of Batcher's network on $n$ words; each virtual access in step 2 takes $2\sqrt m + \log_2(m + \sqrt m) = O(\sqrt m)$ accesses. Over an epoch of $\sqrt m$ virtual accesses this is an amortized overhead of $O(\sqrt m \log^2 m)$. The source takes $\varepsilon = 2^{-2k}$, where $k$ is the parameter of the simulated RAM, whose memory has $2^k$ words.

The hierarchical construction of the same paper improves the overhead to $O((\log t)^3)$ for simulating $t$ steps.

## Depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Proof depends on

- [Batcher's odd-even merge sort sorts every input over every linear order](../../../algorithmic-models-and-classical-problems/sorting-networks/batcher-odd-even-mergesort/odd-even-sorter-sorts.md)
- [Size of Batcher's odd-even merge sort](../../../algorithmic-models-and-classical-problems/sorting-networks/batcher-odd-even-mergesort/length-odd-even-sort-n.md)
- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Expansion

- Padding: sorting n = m + sqrt(m) tagged words with Batcher's network on 2^p wires, where p is the least integer with n <= 2^p (so 2^(p-1) < n <= 2^p), padded with dummy entries, uses O(n log^2 n) comparators and a fixed comparison sequence.
- Random permutation by tags: distinct uniform tags from {1, ..., n^2/epsilon} induce a uniformly random permutation, and the probability of a collision among n tags is at most epsilon.
- Uniformity lemma: when tags are distinct, the sqrt(m) permuted-memory locations reached in an epoch are distinct and uniformly distributed over sqrt(m)-subsets for every virtual access sequence, and each binary search is determined by the location it reaches.

## Sources

- [O. Goldreich and R. Ostrovsky, "Software protection and simulation on oblivious RAMs", *Journal of the ACM* 43(3):431–473, 1996](https://doi.org/10.1145/233551.233553): Section 4 (the "square root" solution): Section 4.1 (memory layout $m + 2\sqrt m$, epochs, shelter, dummy words, Steps (1)–(3)), Section 4.2 (random permutation by oracle tags from $\{1, \dots, n^2/\varepsilon\}$ with collision probability $\varepsilon$, taken as $\varepsilon = 2^{-2k}$ for the application; Batcher's network; binary search by tag) and Section 4.3 (obliviousness and the $O(\sqrt m \log^2 m)$ amortized overhead); Section 5, Theorem 3 (hierarchical $O((\log t)^3)$ overhead)
- [O. Goldreich and R. Ostrovsky, "Software protection and simulation on oblivious RAMs", *Journal of the ACM* 43(3):431–473, 1996, authors' copy — readable copy](https://web.cs.ucla.edu/~rafail/PUBLIC/09JACM.pdf)
