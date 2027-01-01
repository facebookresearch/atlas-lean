# Dietzfelbinger et al.: dynamic perfect hashing

Dietzfelbinger, Karlin, Mehlhorn, Meyer auf der Heide, Rohnert and Tarjan made the Fredman–Komlós–Szemerédi two-level perfect hashing scheme dynamic, giving a linear-space dictionary with constant worst-case lookup time and constant expected amortized update time.

**Theorem (Dietzfelbinger–Karlin–Mehlhorn–Meyer auf der Heide–Rohnert–Tarjan, 1994).** Let $U = \{0, \dots, p - 1\}$ for a prime $p$, and work on a unit-cost word RAM whose words hold elements of $U$, with addition, multiplication and reduction modulo $p$ (and modulo table sizes) in $O(1)$ time, and with access to independent uniformly random elements of $U$. There is a randomized dynamic dictionary that stores the current set $S \subseteq U$, of size $n \ge 0$, in $O(n + 1)$ words (a constant number of words when $S = \emptyset$), and supports $\mathrm{Lookup}(x)$ in $O(1)$ worst-case time and $\mathrm{Insert}(x)$ and $\mathrm{Delete}(x)$ in $O(1)$ expected amortized time: for every sequence of $N$ operations fixed in advance, independently of the random choices of the structure, and starting from the empty dictionary, the expected total time is $O(N)$. The source also proves lower bounds for a class of deterministic hashing-based dictionaries that it defines; they are not part of this statement.

## Expansion

The structure keeps a top-level hash function $h(x) = ((a x) \bmod p) \bmod s$, with $a$ random and $s = \Theta(n)$ buckets, chosen so that the sum of the squares of the bucket sizes is $O(n)$; for each bucket $B_j$ it keeps a second-level function of the same form into a table of size $\Theta(|B_j|^2)$ that is injective on $B_j$, as in the Fredman–Komlós–Szemerédi scheme. Lookups evaluate two hash functions and probe one cell. An insertion that causes a collision in a second-level table, or makes a bucket exceed the capacity its table was built for, rebuilds that table with a fresh random function (doubling its capacity when needed); the whole structure is rebuilt when $n$ leaves a constant-factor range around the size of the last global rebuild or the sum of squared bucket sizes exceeds its linear bound. For the universal class used, with second-level table size a suitable constant times $|B_j|^2$, a random function is injective on a bucket with probability at least $1/2$ and the sum of squared bucket sizes is linear with constant probability, so each rebuild needs $O(1)$ expected attempts, for a fixed update history independent of the hash choices. Charge capacity-triggered changes to growth or shrinkage. Collision-triggered rebuilds can occur immediately, so bound their expected cost by weighting the rebuild charge by its collision probability, not by assuming deterministic spacing.

Key unstated prerequisites needed before this node is ready for formalization:

- Universal hash families and the FKS two-level perfect hashing construction.
- Expected number of attempts to find a perfect second-level function.
- Amortized analysis of periodic global rebuilding.

## Depends on

None.

## Proof depends on

- [Two-level perfect hash table](perfect-hashing/perfect-hashing.md)
- [Expected attempts of the FKS perfect-hashing construction](fks-table-construction/expected-attempts-of-fks-construction.md)
- [Amortized cost of dynamic-table insertion](../linear-structures/dynamic-table/table-insert-amortized.md)

## Sources

- M. Dietzfelbinger, A. Karlin, K. Mehlhorn, F. Meyer auf der Heide, H. Rohnert and R. E. Tarjan, “Dynamic Perfect Hashing: Upper and Lower Bounds”, *SIAM Journal on Computing* 23(4) (1994), 738–761, [doi:10.1137/s0097539791194094](https://doi.org/10.1137/s0097539791194094) (main upper bound theorem; the abstract states $O(1)$ worst-case lookups, $O(1)$ amortized expected insertions and deletions and linear space, and describes the lower bounds for a class of deterministic hashing schemes).
